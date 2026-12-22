import Bpf.Semantics

namespace Bpf

def Insn.mayWriteMemory : Insn → Bool
  | .st .. | .stx .. | .atomic .. | .callHelper .. => true
  | _ => false

namespace Semantics

private theorem branch_regs (s : State) (off : Int) : (branch s off).regs = s.regs := by
  simp only [branch]
  split <;> rfl

private theorem branch_mem (s : State) (off : Int) : (branch s off).mem = s.mem := by
  simp only [branch]
  split <;> rfl

private theorem restore_other (f : Frame) (rs : RegFile) (r : Reg)
    (h : r ∉ [Reg.r6, .r7, .r8, .r9, .r10]) : restore f rs r = rs r := by
  cases r <;> simp_all [restore]

set_option maxHeartbeats 1000000 in
theorem step_frame (o : Oracle) (s : State) (i : Insn) (r : Reg) (h : r ∉ i.writes) :
    (step o s i).regs r = s.regs r := by
  delta step
  cases i with
  | exit =>
    dsimp only
    split
    · rfl
    · exact restore_other _ _ _ h
  | atomic w op f b src off =>
    cases f <;> simp [Insn.writes] at h <;>
      simp only [write, ite_false, Bool.false_eq_true, ite_true] <;>
      split <;> simp [RegFile.set, h]
  | _ =>
    simp [Insn.writes] at h
    simp only [write, load, store, branch_regs, RegFile.set, h, ite_false]
    all_goals split <;> try simp_all only [branch_regs, RegFile.set, ite_false]
    all_goals split <;> simp_all [RegFile.set]

set_option maxHeartbeats 1000000 in
theorem step_mem_frame (o : Oracle) (s : State) (i : Insn) (h : i.mayWriteMemory = false) :
    (step o s i).mem = s.mem := by
  delta step
  cases i <;> simp [Insn.mayWriteMemory] at h <;>
    simp only [write, load, branch_mem]
  all_goals split <;> try simp only [branch_mem]
  all_goals split <;> rfl

theorem r10_preserved (o : Oracle) (s : State) (i : Insn) (h : Reg.r10 ∉ i.writes) :
    (step o s i).regs .r10 = s.regs .r10 := step_frame o s i .r10 h

theorem stepProgram_r10 (o : Oracle) (s : State) (b : ByteArray)
    (h : ∀ i n, decodeAt b s.pc = .ok (i, n) → i.frameTransition = false) :
    (stepProgram o b s).regs .r10 = s.regs .r10 := by
  unfold stepProgram
  split
  · rfl
  split
  · rfl
  next i n he =>
    split
    · rfl
    next hn =>
      apply r10_preserved
      simpa [h i n he] using hn

end Semantics
end Bpf
