import Bpf.Syntax

namespace Bpf

structure RawInsn where
  opcode : UInt8
  regs : UInt8
  off : Int16
  imm : Int32
  deriving DecidableEq, Repr

namespace Wire

structure Fields where
  opcode : UInt8
  dst : Reg
  src : Reg
  off : Int16
  imm : Int32
  high : Int32
  deriving DecidableEq

def AluOp.code : AluOp → UInt8
  | .add => 0
  | .sub => 1
  | .mul => 2
  | .div => 3
  | .sdiv => 3
  | .mod => 9
  | .smod => 9
  | .or => 4
  | .and => 5
  | .lsh => 6
  | .rsh => 7
  | .neg => 8
  | .xor => 10
  | .mov => 11
  | .movsx8 => 11
  | .movsx16 => 11
  | .movsx32 => 11
  | .arsh => 12

def JumpOp.code : JumpOp → UInt8
  | .eq => 1
  | .gt => 2
  | .ge => 3
  | .set => 4
  | .ne => 5
  | .sgt => 6
  | .sge => 7
  | .lt => 10
  | .le => 11
  | .slt => 12
  | .sle => 13

def MemSize.code : MemSize → UInt8
  | .b1 => 0x10
  | .b2 => 0x08
  | .b4 => 0
  | .b8 => 0x18

def EndianOp.code : EndianOp → UInt8
  | .toLE => 0xd4
  | .toBE => 0xdc
  | .bswap => 0xd7

def EndWidth.code : EndWidth → Int32
  | .e16 => 16
  | .e32 => 32
  | .e64 => 64

def Pseudo.code : Pseudo → Reg
  | .literal => .r0
  | .mapFd => .r1
  | .mapValue => .r2
  | .variable => .r3
  | .code => .r4
  | .mapIdx => .r5
  | .mapIdxValue => .r6

def AtomicOp.code : AtomicOp → Int32
  | .add => 0
  | .or => 0x40
  | .and => 0x50
  | .xor => 0xa0
  | .xchg => 0xe0
  | .cmpxchg => 0xf0

def aluOffset : AluOp → Int16
  | .sdiv | .smod => 1
  | .movsx8 => 8
  | .movsx16 => 16
  | .movsx32 => 32
  | _ => 0

def binary (code : UInt8) (dst : Reg) (off : Int16) : Src → Fields
  | .reg r => ⟨code + 8, dst, r, off, 0, 0⟩
  | .imm n => ⟨code, dst, .r0, off, n, 0⟩

def fields : Insn → Fields
  | .alu w op d s =>
    binary (AluOp.code op * 16 + if w == .w32 then 4 else 7) d (aluOffset op) s
  | .endian op d w => ⟨EndianOp.code op, d, .r0, 0, EndWidth.code w, 0⟩
  | .ja off => ⟨5, .r0, .r0, off, 0, 0⟩
  | .ja32 off => ⟨6, .r0, .r0, 0, off, 0⟩
  | .jcond w op d s off =>
    binary (JumpOp.code op * 16 + if w == .w32 then 6 else 5) d off s
  | .ldx z d b off => ⟨0x61 + MemSize.code z, d, b, off, 0, 0⟩
  | .ldxSx z d b off => ⟨0x81 + MemSize.code z, d, b, off, 0, 0⟩
  | .st z b off n => ⟨0x62 + MemSize.code z, b, .r0, off, n, 0⟩
  | .stx z b r off => ⟨0x63 + MemSize.code z, b, r, off, 0, 0⟩
  | .ldImm64 d k l h => ⟨0x18, d, Pseudo.code k, 0, l, h⟩
  | .atomic w op fetch b r off =>
    ⟨if w == .w32 then 0xc3 else 0xdb, b, r, off,
      AtomicOp.code op + (if fetch then 1 else 0), 0⟩
  | .callHelper k n => ⟨0x85, .r0, if k == .staticId then .r0 else .r2, 0, n, 0⟩
  | .callLocal n => ⟨0x85, .r0, .r1, 0, n, 0⟩
  | .exit => ⟨0x95, .r0, .r0, 0, 0, 0⟩
  | .packet z idx n =>
    ⟨(if idx.isSome then 0x40 else 0x20) + MemSize.code z, .r0, idx.getD .r0, 0, n, 0⟩

def pack (d s : Reg) : UInt8 := d.toUInt8 + s.toUInt8 * 16

def byte (n shift : Nat) : UInt8 := UInt8.ofNat (n / 2^shift)

def bytes (f : Fields) : ByteArray :=
  let o := f.off.toUInt16.toNat
  let n := f.imm.toUInt32.toNat
  let h := f.high.toUInt32.toNat
  let a := #[f.opcode, pack f.dst f.src, byte o 0, byte o 8,
    byte n 0, byte n 8, byte n 16, byte n 24]
  if f.opcode == 0x18 then
    ⟨a ++ #[0, 0, 0, 0, byte h 0, byte h 8, byte h 16, byte h 24]⟩
  else ⟨a⟩

end Wire

def encode (i : Insn) : ByteArray := Wire.bytes (Wire.fields i)

end Bpf
