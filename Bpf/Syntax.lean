import Std

namespace Bpf

inductive Reg where
  | r0 | r1 | r2 | r3 | r4 | r5 | r6 | r7 | r8 | r9 | r10
  deriving DecidableEq, Repr

inductive Width where
  | w32 | w64
  deriving DecidableEq, Repr

inductive MemSize where
  | b1 | b2 | b4 | b8
  deriving DecidableEq, Repr

inductive EndianOp where
  | toLE | toBE | bswap
  deriving DecidableEq, Repr

inductive EndWidth where
  | e16 | e32 | e64
  deriving DecidableEq, Repr

inductive AluOp where
  | add | sub | mul | div | sdiv | mod | smod | or | and | lsh | rsh | neg | xor | mov | movsx8 | movsx16 | movsx32 | arsh
  deriving DecidableEq, Repr

inductive JumpOp where
  | eq | gt | ge | set | ne | sgt | sge | lt | le | slt | sle
  deriving DecidableEq, Repr

inductive AtomicOp where
  | add | or | and | xor | xchg | cmpxchg
  deriving DecidableEq, Repr

inductive Pseudo where
  | literal | mapFd | mapValue | variable | code | mapIdx | mapIdxValue
  deriving DecidableEq, Repr

inductive HelperKind where
  | staticId | btfId
  deriving DecidableEq, Repr

def Reg.toUInt8 : Reg → UInt8
  | .r0 => 0
  | .r1 => 1
  | .r2 => 2
  | .r3 => 3
  | .r4 => 4
  | .r5 => 5
  | .r6 => 6
  | .r7 => 7
  | .r8 => 8
  | .r9 => 9
  | .r10 => 10

def Reg.ofUInt8? : UInt8 → Option Reg
  | 0 => some .r0
  | 1 => some .r1
  | 2 => some .r2
  | 3 => some .r3
  | 4 => some .r4
  | 5 => some .r5
  | 6 => some .r6
  | 7 => some .r7
  | 8 => some .r8
  | 9 => some .r9
  | 10 => some .r10
  | _ => none

def Width.bits : Width → Nat
  | .w32 => 32
  | .w64 => 64

def MemSize.bytes : MemSize → Nat
  | .b1 => 1
  | .b2 => 2
  | .b4 => 4
  | .b8 => 8

inductive Src where
  | reg (r : Reg)
  | imm (value : Int32)
  deriving DecidableEq, Repr

inductive Insn where
  | alu (w : Width) (op : AluOp) (dst : Reg) (src : Src)
  | endian (op : EndianOp) (dst : Reg) (width : EndWidth)
  | ja (off : Int16)
  | ja32 (off : Int32)
  | jcond (w : Width) (op : JumpOp) (dst : Reg) (src : Src) (off : Int16)
  | ldx (size : MemSize) (dst base : Reg) (off : Int16)
  | ldxSx (size : MemSize) (dst base : Reg) (off : Int16)
  | st (size : MemSize) (base : Reg) (off : Int16) (value : Int32)
  | stx (size : MemSize) (base src : Reg) (off : Int16)
  | ldImm64 (dst : Reg) (kind : Pseudo) (lo hi : Int32)
  | atomic (w : Width) (op : AtomicOp) (fetch : Bool) (base src : Reg) (off : Int16)
  | callHelper (kind : HelperKind) (id : Int32)
  | callLocal (off : Int32)
  | exit
  | packet (size : MemSize) (index : Option Reg) (off : Int32)
  deriving DecidableEq, Repr

def Insn.slots : Insn → Nat
  | .ldImm64 .. => 2
  | _ => 1

/-- Encoding constraints. Register write permissions are checked at execution. -/
def Insn.wellFormed : Insn → Bool
  | .alu _ .neg _ src => src == .imm 0
  | .alu w op _ src =>
    match op with
    | .movsx8 | .movsx16 | .movsx32 =>
      (src matches .reg _) && (op != .movsx32 || w == .w64)
    | _ => true
  | .atomic _ .xchg fetch .. | .atomic _ .cmpxchg fetch .. => fetch
  | .ldxSx size .. | .packet size .. => size != .b8
  | .ldImm64 _ kind _ hi =>
    match kind with
    | .literal | .mapValue | .mapIdxValue => true
    | _ => hi == 0
  | _ => true

end Bpf
