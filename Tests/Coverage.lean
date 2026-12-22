import Bpf.CodecProofs

namespace Bpf.Tests

/-- One encodable witness for every instruction constructor. -/
def representatives : List Insn :=
  [.alu .w64 .movsx32 .r2 (.reg .r1), .endian .bswap .r2 .e64, .ja (-2), .ja32 123456,
   .jcond .w32 .sge .r2 (.imm (-1)) 3, .ldx .b8 .r1 .r10 (-8),
   .ldxSx .b4 .r2 .r3 4, .st .b2 .r1 4 42, .stx .b1 .r2 .r3 0,
   .ldImm64 .r0 .literal 7 (-1), .atomic .w32 .cmpxchg true .r1 .r2 4,
   .callHelper .btfId 3, .callLocal (-4), .exit, .packet .b2 (some .r1) 12]

theorem covered : ∀ i ∈ representatives, i.wellFormed = true := by decide +kernel

theorem roundtrips (i : Insn) (h : i ∈ representatives) :
    decodeAt (encode i) 0 = .ok (i, i.slots) := decode_encode i (covered i h)

end Bpf.Tests
