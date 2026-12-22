import Bpf.Semantics

namespace Bpf.Tests
open Semantics

theorem signed_remainder : evalAlu .w64 .smod (-13) 3 = -1 := by decide +kernel

theorem mod32_zero : evalAlu .w32 .mod 0x100000037 0 = 55 := by decide +kernel

theorem sx32 : evalAlu .w32 .movsx8 0 128 = 0xffffff80 := by decide +kernel

theorem host_big : evalEndian .toLE .e16 0x123456 .big = 0x5634 := by decide +kernel

theorem signed_branch : evalJump .w32 .slt 0xffffffff 1 = true := by decide +kernel

theorem compare_exchange :
    evalAtomic .w32 .cmpxchg 3 8 0x100000003 = 8 ∧
    evalAtomic .w32 .cmpxchg 3 8 4 = 3 := by decide +kernel

theorem store_wrap :
    loadLE (storeLE (fun _ => 0) (-1) 2 0x1234) (-1) 2 = 0x1234 := by decide +kernel

end Bpf.Tests
