import Bpf.Decode

namespace Bpf.Tests

local instance : DecidableEq (Except DecodeError (Insn × Nat))
  | .ok a, .ok b => decidable_of_iff (a = b) ⟨congrArg _, Except.ok.inj⟩
  | .error a, .error b => decidable_of_iff (a = b) ⟨congrArg _, Except.error.inj⟩
  | .ok _, .error _ | .error _, .ok _ => isFalse (by intro h; cases h)

theorem reject_bad_dst :
    decodeAt ⟨#[7, 11, 0, 0, 0, 0, 0, 0]⟩ 0 = .error .invalidRegister := by
  decide +kernel

theorem reject_bad_src :
    decodeAt ⟨#[0x0f, 0xb0, 0, 0, 0, 0, 0, 0]⟩ 0 = .error .invalidRegister := by
  decide +kernel

theorem reject_short_wide :
    decodeAt ⟨#[0x18, 0, 0, 0, 1, 0, 0, 0]⟩ 0 = .error .truncatedWide := by
  decide +kernel

theorem reject_reserved_add :
    decodeAt ⟨#[7, 0, 1, 0, 0, 0, 0, 0]⟩ 0 = .error .invalidEncoding := by
  decide +kernel

theorem reject_bad_end :
    decodeAt ⟨#[0xd4, 0, 0, 0, 24, 0, 0, 0]⟩ 0 = .error .invalidEncoding := by
  decide +kernel

theorem reject_bad_atomic :
    decodeAt ⟨#[0xc3, 0, 0, 0, 2, 0, 0, 0]⟩ 0 = .error .invalidEncoding := by
  decide +kernel

theorem reject_bad_continuation :
    decodeAt ⟨#[0x18, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]⟩ 0 = .error .reservedContinuation := by
  decide +kernel

theorem reject_bad_movsx :
    decodeAt ⟨#[0xbf, 0, 24, 0, 0, 0, 0, 0]⟩ 0 = .error .invalidEncoding := by
  decide +kernel

theorem reject_bad_div :
    decodeAt ⟨#[0x37, 0, 2, 0, 0, 0, 0, 0]⟩ 0 = .error .invalidEncoding := by
  decide +kernel

theorem reject_bad_mode :
    decodeAt ⟨#[0xff, 0, 0, 0, 0, 0, 0, 0]⟩ 0 = .error .invalidEncoding := by
  decide +kernel

theorem reject_bad_sx_width :
    decodeAt ⟨#[0xbc, 0, 32, 0, 0, 0, 0, 0]⟩ 0 = .error .invalidEncoding := by
  decide +kernel

theorem reject_bad_pseudo_high :
    decodeAt ⟨#[0x18, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]⟩ 0 = .error .invalidEncoding := by
  decide +kernel

theorem reject_bad_bswap_source :
    decodeAt ⟨#[0xdf, 1, 0, 0, 16, 0, 0, 0]⟩ 0 = .error .invalidEncoding := by
  decide +kernel

theorem wire_negative_offset :
    decodeAt ⟨#[0x79, 0xa1, 0xf8, 0xff, 0, 0, 0, 0]⟩ 0 = .ok (.ldx .b8 .r1 .r10 (-8), 1) := by
  decide +kernel

theorem wire_wide :
    encode (.ldImm64 .r3 .literal 0x11223344 0x55667788) =
      ⟨#[0x18, 3, 0, 0, 0x44, 0x33, 0x22, 0x11, 0, 0, 0, 0, 0x88, 0x77, 0x66, 0x55]⟩ := by
  decide +kernel

end Bpf.Tests
