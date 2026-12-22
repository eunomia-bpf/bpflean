import Bpf.State

namespace Bpf
namespace Semantics

def minInt (w : Nat) : BitVec w := BitVec.ofNat w (2 ^ (w-1))

def evalDivMod (signed rem : Bool) {w : Nat} (x y : BitVec w) : BitVec w :=
  if y = 0 then if rem then x else 0
  else if signed then
    if x = minInt w ∧ y = -1 then if rem then 0 else x
    else if rem then x.srem y else x.sdiv y
  else if rem then x % y else x / y

def shiftCount (w : Nat) (y : BitVec w) : Nat := y.toNat % w

def alu {w : Nat} (op : AluOp) (x y : BitVec w) : BitVec w :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => evalDivMod false false x y
  | .mod => evalDivMod false true x y
  | .sdiv => evalDivMod true false x y
  | .smod => evalDivMod true true x y
  | .or => x ||| y
  | .and => x &&& y
  | .xor => x ^^^ y
  | .lsh => x <<< shiftCount w y
  | .rsh => x >>> shiftCount w y
  | .arsh => x.sshiftRight (shiftCount w y)
  | .neg => -x
  | .mov => y
  | .movsx8 => (y.setWidth 8).signExtend w
  | .movsx16 => (y.setWidth 16).signExtend w
  | .movsx32 => (y.setWidth 32).signExtend w

def evalAlu (w : Width) (op : AluOp) (x y : Word) : Word :=
  (alu op (x.setWidth w.bits) (y.setWidth w.bits)).setWidth 64

def evalEndian (op : EndianOp) (size : EndWidth) (v : Word)
    (host : Endianness := .little) : Word :=
  let swap : Bool := match op with
    | .toLE => host == .big
    | .toBE => host == .little
    | .bswap => true
  let n := match size with
    | .e16 => 2
    | .e32 => 4
    | .e64 => 8
  ((if swap then reverseBytes n v else v).setWidth (8*n)).setWidth 64

def evalJump (w : Width) (op : JumpOp) (lhs rhs : Word) : Bool :=
  let x := lhs.setWidth w.bits
  let y := rhs.setWidth w.bits
  match op with
  | .eq => x == y
  | .ne => x != y
  | .set => x &&& y != 0
  | .gt => y < x
  | .ge => y ≤ x
  | .lt => x < y
  | .le => x ≤ y
  | .sgt => y.slt x
  | .sge => !(x.slt y)
  | .slt => x.slt y
  | .sle => !(y.slt x)

def evalAtomic (w : Width) (op : AtomicOp) (old src r0 : Word) : Word :=
  let a := old.setWidth w.bits
  let b := src.setWidth w.bits
  let v := match op with
    | .add => a + b
    | .and => a &&& b
    | .or => a ||| b
    | .xor => a ^^^ b
    | .xchg => b
    | .cmpxchg => if a = r0.setWidth w.bits then b else a
  v.setWidth 64

def fetchReg (op : AtomicOp) (src : Reg) : Reg :=
  if op == .cmpxchg then .r0 else src

end Semantics

def Insn.writes : Insn → List Reg
  | .alu _ _ d _ | .endian _ d _ | .ldx _ d .. | .ldxSx _ d .. | .ldImm64 d .. => [d]
  | .atomic _ op fetch _ src _ => if fetch then [Semantics.fetchReg op src] else []
  | .packet .. | .callHelper .. => [.r0]
  | .callLocal .. => [.r10]
  | .exit => [.r6, .r7, .r8, .r9, .r10]
  | .ja .. | .ja32 .. | .jcond .. | .st .. | .stx .. => []

def Insn.frameTransition : Insn → Bool
  | .callLocal .. | .exit => true
  | _ => false

namespace Semantics

def source (s : State) : Src → Word
  | .imm n => n.toBitVec.signExtend 64
  | .reg r => s.regs r

def write (s : State) (d : Reg) (v : Word) (slots : Nat := 1) : State :=
  { s with pc := s.pc + slots, regs := s.regs.set d v }

def branch (s : State) (off : Int) : State :=
  let target := (s.pc : Int) + 1 + off
  if target < 0 then { s with fault := some .badPc }
  else { s with pc := target.toNat }

def address (s : State) (base : Reg) (off : Int16) : Word :=
  s.regs base + off.toBitVec.signExtend 64

def load (o : Oracle) (s : State) (z : MemSize) (d b : Reg) (off : Int16) (sx : Bool) : State :=
  let a := address s b off
  let x := loadLE s.mem a z.bytes
  if o.access a z.bytes false then
    write s d (if sx then (x.setWidth (8*z.bytes)).signExtend 64 else x)
  else { s with fault := some .memory }

def store (o : Oracle) (s : State) (z : MemSize) (b : Reg) (off : Int16) (v : Word) : State :=
  let a := address s b off
  if o.access a z.bytes true then
    { s with pc := s.pc + 1, mem := storeLE s.mem a z.bytes v }
  else { s with fault := some .memory }

def saveFrame (s : State) : Frame :=
  ⟨s.pc + 1, s.regs .r6, s.regs .r7, s.regs .r8, s.regs .r9, s.regs .r10⟩

def restore (f : Frame) (rs : RegFile) : RegFile
  | .r6 => f.r6
  | .r7 => f.r7
  | .r8 => f.r8
  | .r9 => f.r9
  | .r10 => f.framePtr
  | r => rs r

def step (o : Oracle) (s : State) (i : Insn) : State :=
  match i with
  | .alu w op d src => write s d (evalAlu w op (s.regs d) (source s src))
  | .endian op d z => write s d (evalEndian op z (s.regs d) o.host)
  | .ja off => branch s off.toInt
  | .ja32 off => branch s off.toInt
  | .jcond w op d src off =>
    branch s (if evalJump w op (s.regs d) (source s src) then off.toInt else 0)
  | .ldx z d b off => load o s z d b off false
  | .ldxSx z d b off => load o s z d b off true
  | .st z b off n => store o s z b off (n.toBitVec.signExtend 64)
  | .stx z b r off => store o s z b off (s.regs r)
  | .ldImm64 d k l h =>
    let value := if k == .literal then
        some ((h.toBitVec.setWidth 64 <<< 32) ||| l.toBitVec.setWidth 64)
      else o.resolve k l h s.pc
    match value with
    | some x => write s d x 2
    | none => { s with fault := some .unresolved }
  | .atomic w op fetch b r off =>
    let a := address s b off
    let n := w.bits / 8
    if o.access a n false && o.access a n true then
      let old := loadLE s.mem a n
      let v := evalAtomic w op old (s.regs r) (s.regs .r0)
      let t := { s with mem := storeLE s.mem a n v }
      if fetch then write t (fetchReg op r) ((old.setWidth w.bits).setWidth 64)
      else { t with pc := s.pc + 1 }
    else { s with fault := some .memory }
  | .callHelper k id =>
    match o.helper k id s.regs s.mem with
    | some (v, m) => write { s with mem := m } .r0 v
    | none => { s with fault := some .unresolved }
  | .callLocal off =>
    let t := branch s off.toInt
    if t.fault.isSome then t
    else if s.frames.length ≥ 8 then { s with fault := some .depth }
    else { t with frames := saveFrame s :: s.frames,
                  regs := s.regs.set .r10 (o.stackBase (s.frames.length + 1)) }
  | .exit =>
    match s.frames with
    | [] => { s with halted := true }
    | f :: fs => { s with frames := fs, regs := restore f s.regs, pc := f.retPc }
  | .packet z idx off =>
    let pos := off.toBitVec.signExtend 64 + (idx.map s.regs).getD 0
    match o.packet pos z with
    | some x => write s .r0 x
    | none => { s with fault := some .memory }

def stopped (s : State) : Bool := s.halted || s.fault.isSome

def stepProgram (o : Oracle) (bytes : ByteArray) (s : State) : State :=
  if stopped s then s
  else match decodeAt bytes s.pc with
    | .error e => { s with fault := some (.decode e) }
    | .ok (i, _) =>
      if !i.frameTransition && i.writes.contains .r10 then { s with fault := some .readOnly }
      else step o s i

def run (o : Oracle) (bytes : ByteArray) : Nat → State → State
  | 0, s => s
  | n+1, s => if stopped s then s else run o bytes n (stepProgram o bytes s)

end Semantics
end Bpf
