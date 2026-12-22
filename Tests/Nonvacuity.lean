import Bpf.Semantics

namespace Bpf.Tests
open Semantics

private def loop : ByteArray :=
  encode (.alu .w64 .mov .r0 (.imm 3)) ++
  encode (.alu .w64 .sub .r0 (.imm 1)) ++
  encode (.jcond .w64 .ne .r0 (.imm 0) (-2)) ++ encode .exit

theorem loop_terminates :
    (run {} loop 8 {}).halted = true ∧ (run {} loop 8 {}).regs .r0 = 0 ∧
    (run {} loop 7 {}).halted = false := by decide +kernel

theorem protected_pointer :
    (stepProgram {} (encode (.alu .w64 .mov .r10 (.imm 0))) {}).fault = some .readOnly := by
  decide +kernel

theorem memory_denied :
    (step { access := fun _ _ _ => false } {} (.ldx .b4 .r1 .r2 0)).fault = some .memory := by
  decide +kernel

theorem depth_bound :
    let s : State := { frames := List.replicate 8 (saveFrame {}) }
    (step {} s (.callLocal 0)).fault = some .depth := by decide +kernel

theorem cas_fetch :
    let s : State := { mem := storeLE (fun _ => 0) 0 4 5,
                       regs := fun r => if r = .r0 then 5 else 0 }
    let t := step {} s (.atomic .w32 .cmpxchg true .r1 .r2 0)
    t.regs .r0 = 5 ∧ loadLE t.mem 0 4 = 0 := by decide +kernel

end Bpf.Tests
