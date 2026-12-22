import Bpf.Encode

namespace Bpf

inductive DecodeError where
  | outOfBounds | invalidRegister | truncatedWide | reservedContinuation | invalidEncoding
  deriving DecidableEq, Repr

namespace Wire

def le16 (a b : UInt8) : Int16 :=
  (UInt16.ofNat (a.toNat + 256 * b.toNat)).toInt16

def le32 (a b c d : UInt8) : Int32 :=
  (UInt32.ofNat (a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat)).toInt32

def raw (b : ByteArray) (p : Nat) : RawInsn :=
  let atByte := fun j => b.data[p + j]?.getD 0
  ⟨atByte 0, atByte 1, le16 (atByte 2) (atByte 3),
    le32 (atByte 4) (atByte 5) (atByte 6) (atByte 7)⟩

def unpack (r : RawInsn) (hi : Int32) : Except DecodeError Fields :=
  match Reg.ofUInt8? (r.regs &&& 15), Reg.ofUInt8? (r.regs >>> 4) with
  | some d, some s => .ok ⟨r.opcode, d, s, r.off, r.imm, hi⟩
  | _, _ => .error .invalidRegister

def readFields (b : ByteArray) (pc : Nat) : Except DecodeError Fields :=
  let p := 8 * pc
  let r := raw b p
  if p + 8 > b.size then .error .outOfBounds
  else if r.opcode = 0x18 then
    let t := raw b (p+8)
    if p + 16 > b.size then .error .truncatedWide
    else if t.opcode != 0 || t.regs != 0 || t.off != 0 then .error .reservedContinuation
    else unpack r t.imm
  else unpack r 0

private def aluOp (off : Int16) : Nat → AluOp
  | 0 => .add
  | 1 => .sub
  | 2 => .mul
  | 3 => if off == 1 then .sdiv else .div
  | 4 => .or
  | 5 => .and
  | 6 => .lsh
  | 7 => .rsh
  | 8 => .neg
  | 9 => if off == 1 then .smod else .mod
  | 10 => .xor
  | 11 => match off with
    | 8 => .movsx8
    | 16 => .movsx16
    | 32 => .movsx32
    | _ => .mov
  | _ => .arsh

private def jumpOp : Nat → JumpOp
  | 1 => .eq
  | 2 => .gt
  | 3 => .ge
  | 4 => .set
  | 5 => .ne
  | 6 => .sgt
  | 7 => .sge
  | 10 => .lt
  | 11 => .le
  | 12 => .slt
  | _ => .sle

private def atomicOp : Nat → AtomicOp
  | 0 => .add
  | 0x40 => .or
  | 0x50 => .and
  | 0xa0 => .xor
  | 0xe0 => .xchg
  | _ => .cmpxchg

private def pseudo : Reg → Pseudo
  | .r0 => .literal
  | .r1 => .mapFd
  | .r2 => .mapValue
  | .r3 => .variable
  | .r4 => .code
  | .r5 => .mapIdx
  | _ => .mapIdxValue

/-- Select a candidate. The canonical field comparison below rejects all unused
    bits, unknown selectors and noncanonical combinations in one place. -/
def candidate (f : Fields) : Insn :=
  let op := f.opcode.toNat
  let k := op / 16
  let src := if op % 16 < 8 then Src.imm f.imm else Src.reg f.src
  let z : MemSize := match op / 8 % 4 * 8 with
    | 0 => .b4
    | 8 => .b2
    | 16 => .b1
    | _ => .b8
  match op with
  | 0x18 => .ldImm64 f.dst (pseudo f.src) f.imm f.high
  | 0xd4 | 0xdc | 0xd7 =>
    .endian (if op == 0xd4 then .toLE else if op == 0xdc then .toBE else .bswap)
      f.dst (if f.imm == 16 then .e16 else if f.imm == 32 then .e32 else .e64)
  | 5 => .ja f.off
  | 6 => .ja32 f.imm
  | 0x85 => match f.src with
    | .r0 => .callHelper .staticId f.imm
    | .r1 => .callLocal f.imm
    | _ => .callHelper .btfId f.imm
  | 0x95 => .exit
  | 0xc3 | 0xdb => .atomic (if op == 0xc3 then .w32 else .w64)
      (atomicOp (f.imm.toUInt32.toNat / 2 * 2)) (f.imm.toUInt32.toNat % 2 == 1) f.dst f.src f.off
  | _ => match op % 8 with
    | 4 => .alu .w32 (aluOp f.off k) f.dst src
    | 7 => .alu .w64 (aluOp f.off k) f.dst src
    | 5 => .jcond .w64 (jumpOp k) f.dst src f.off
    | 6 => .jcond .w32 (jumpOp k) f.dst src f.off
    | 1 => if op < 0x80 then .ldx z f.dst f.src f.off else .ldxSx z f.dst f.src f.off
    | 2 => .st z f.dst f.off f.imm
    | 3 => .stx z f.dst f.src f.off
    | _ => .packet z (if op < 0x40 then none else some f.src) f.imm

end Wire
open Wire

def decodeAt (bytes : ByteArray) (pc : Nat) : Except DecodeError (Insn × Nat) :=
  match readFields bytes pc with
  | .error e => .error e
  | .ok f =>
    let i := candidate f
    if i.wellFormed = true ∧ fields i = f then .ok (i, i.slots)
    else .error .invalidEncoding

theorem decode_deterministic {b : ByteArray} {pc : Nat} {x y : Insn × Nat}
    (hx : decodeAt b pc = .ok x) (hy : decodeAt b pc = .ok y) : x = y :=
  Except.ok.inj (hx.symm.trans hy)

end Bpf
