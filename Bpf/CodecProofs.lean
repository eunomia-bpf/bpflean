import Bpf.Decode

namespace Bpf
open Wire

private theorem byte_val (n s : Nat) : (byte n s).toNat = n / 2^s % 256 := by rfl

private theorem le16_bytes (n : Int16) :
    le16 (byte n.toUInt16.toNat 0) (byte n.toUInt16.toNat 8) = n := by
  unfold le16
  simp only [byte_val]
  have h := n.toUInt16.toNat_lt
  have e : ∀ k : Nat, k < 2^16 → k / 2^0 % 256 + 256 * (k / 2^8 % 256) = k := by intros; omega
  rw [e _ h, UInt16.ofNat_toNat]
  rfl

private theorem le32_bytes (n : Int32) :
    le32 (byte n.toUInt32.toNat 0) (byte n.toUInt32.toNat 8)
      (byte n.toUInt32.toNat 16) (byte n.toUInt32.toNat 24) = n := by
  unfold le32
  simp only [byte_val]
  have h := n.toUInt32.toNat_lt
  have e : ∀ k : Nat, k < 2^32 →
      k / 2^0 % 256 + 256 * (k / 2^8 % 256) + 65536 * (k / 2^16 % 256)
       + 16777216 * (k / 2^24 % 256) = k := by intros; omega
  rw [e _ h, UInt32.ofNat_toNat]
  rfl

set_option maxHeartbeats 4000000 in
private theorem unpack_pack (d s : Reg) (op : UInt8) (off : Int16) (v h : Int32) :
    unpack ⟨op, pack d s, off, v⟩ h = .ok ⟨op, d, s, off, v, h⟩ := by
  have u : Reg.ofUInt8? (pack d s &&& 15) = some d ∧
      Reg.ofUInt8? (pack d s >>> 4) = some s := by
    cases d <;> cases s <;> decide +kernel
  simp only [unpack, u.1, u.2]

private theorem bytes_size (f : Fields) :
    (bytes f).size = if f.opcode == 0x18 then 16 else 8 := by
  unfold bytes
  split <;> with_unfolding_all rfl

private theorem raw_bytes (f : Fields) :
    raw (bytes f) 0 = ⟨f.opcode, pack f.dst f.src, f.off, f.imm⟩ := by
  simp only [bytes]
  split <;> simp [raw, le16_bytes, le32_bytes]

private theorem raw_high (f : Fields) (h : f.opcode = 0x18) :
    raw (bytes f) 8 = ⟨0, 0, 0, f.high⟩ := by
  simp [bytes, h, raw, le32_bytes]
  rfl

private theorem read_bytes (f : Fields) (h : f.opcode ≠ 0x18 → f.high = 0) :
    readFields (bytes f) 0 = .ok f := by
  simp only [readFields, Nat.mul_zero, Nat.zero_add, raw_bytes, bytes_size]
  by_cases hw : f.opcode = 0x18
  · rw [raw_high f hw]
    simp [hw, unpack_pack]
    rw [← hw]
  · simp [hw, unpack_pack]
    rw [← h hw]

set_option maxHeartbeats 6000000 in
private theorem candidate_fields (i : Insn) : candidate (fields i) = i := by
  cases i with
  | alu w op d s => cases w <;> cases op <;> cases s <;>
    simp [fields, candidate, binary, AluOp.code, aluOffset] <;> decide +kernel
  | endian op d w => cases op <;> cases w <;>
    simp [fields, candidate, EndianOp.code, EndWidth.code] <;> decide +kernel
  | jcond w op d s off => cases w <;> cases op <;> cases s <;>
    simp [fields, candidate, binary, JumpOp.code] <;> decide +kernel
  | ldx z | ldxSx z | st z | stx z => cases z <;>
    simp [fields, candidate, MemSize.code] <;> decide +kernel
  | ldImm64 d k => cases k <;>
    simp [fields, candidate] <;> decide +kernel
  | atomic w op f => cases w <;> cases op <;> cases f <;>
    simp [fields, candidate, AtomicOp.code] <;> decide +kernel
  | callHelper k => cases k <;>
    simp [fields, candidate] <;> decide +kernel
  | packet z idx => cases z <;> cases idx <;>
    simp [fields, candidate, MemSize.code] <;> decide +kernel
  | _ =>
    simp [fields, candidate] <;> decide +kernel

set_option maxHeartbeats 6000000 in
private theorem layout (i : Insn) :
    (if (fields i).opcode == 0x18 then 16 else 8) = 8 * i.slots ∧
    ((fields i).opcode ≠ 0x18 → (fields i).high = 0) := by
  cases i with
  | alu w op d s => cases w <;> cases op <;> cases s <;>
      simp [fields, binary, AluOp.code, Insn.slots]
  | jcond w op d s off => cases w <;> cases op <;> cases s <;>
      simp [fields, binary, JumpOp.code, Insn.slots]
  | endian op => cases op <;> simp [fields, EndianOp.code, Insn.slots]
  | ldx z | ldxSx z | st z | stx z =>
    cases z <;> simp [fields, MemSize.code, Insn.slots]
  | atomic w => cases w <;> simp [fields, Insn.slots]
  | packet z idx => cases z <;> cases idx <;> simp [fields, MemSize.code, Insn.slots]
  | _ => simp [fields, Insn.slots]

theorem encode_size (i : Insn) : (encode i).size = 8 * i.slots :=
  (bytes_size _).trans (layout i).1

theorem decode_encode (i : Insn) (h : i.wellFormed) :
    decodeAt (encode i) 0 = .ok (i, i.slots) := by
  simp only [decodeAt, encode, read_bytes _ (layout i).2, candidate_fields]
  simp [h]

end Bpf
