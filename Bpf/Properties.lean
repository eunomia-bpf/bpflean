import Bpf.Semantics

namespace Bpf.Semantics

theorem evalDivMod_zero {w : Nat} (signed rem : Bool) (x : BitVec w) :
    evalDivMod signed rem x 0 = if rem then x else 0 := by simp [evalDivMod]

theorem evalDivMod_smin_neg1 (w : Width) (rem : Bool) :
    evalDivMod true rem (minInt w.bits) (-1) = if rem then 0 else minInt w.bits := by
  have h : (-1 : BitVec w.bits) ≠ 0 := by cases w <;> decide +kernel
  unfold evalDivMod
  rw [ite_eq_right_iff.mpr (fun he => (h he).elim)]
  simp

theorem evalAlu_shift_masked (w : Width) (x y : Word) :
    let a := x.setWidth w.bits
    let n := y.toNat % w.bits
    evalAlu w .lsh x y = (a <<< n).setWidth 64 ∧
    evalAlu w .rsh x y = (a >>> n).setWidth 64 ∧
    evalAlu w .arsh x y = (a.sshiftRight n).setWidth 64 := by
  have h : shiftCount w.bits (y.setWidth w.bits) = y.toNat % w.bits := by
    simp only [shiftCount, BitVec.toNat_setWidth]
    apply Nat.mod_mod_of_dvd
    cases w <;> decide +kernel
  simp only [evalAlu, alu, h, and_self]

private theorem upper_zero (x : BitVec 32) : x.setWidth 64 >>> 32 = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  have h := x.isLt
  change x.toNat % 2^64 / 2^32 = 0
  omega

theorem step_alu32_upper_zero (o : Oracle) (s : State) (op : AluOp) (d : Reg) (src : Src) :
    (step o s (.alu .w32 op d src)).regs d >>> 32 = 0 := by
  simp only [step, write, RegFile.set, ite_true, evalAlu, Width.bits, upper_zero]

theorem step_end32_upper_zero (o : Oracle) (s : State) (op : EndianOp) (d : Reg) :
    (step o s (.endian op d .e32)).regs d >>> 32 = 0 := by
  simp only [step, write, RegFile.set, ite_true, evalEndian]
  exact upper_zero _

theorem step_atomic32_upper_zero (o : Oracle) (s : State) (op : AtomicOp) (b r : Reg)
    (off : Int16) (h : (step o s (.atomic .w32 op true b r off)).fault = none) :
    (step o s (.atomic .w32 op true b r off)).regs (fetchReg op r) >>> 32 = 0 := by
  simp only [step, write, ite_true, Width.bits] at *
  split
  · simp only [RegFile.set, ite_true]
    exact upper_zero _
  · simp_all

/-- The body may change all registers before returning through the saved frame. -/
theorem local_call_exit_callee_saved (o : Oracle) (s : State) (off : Int32)
    (rs : RegFile) (m : Memory) (ok : s.fault = none)
    (depth : s.frames.length < 8) (target : 0 ≤ (s.pc : Int) + 1 + off.toInt) :
    let callee := step o s (.callLocal off)
    let ret := step o { callee with regs := rs, mem := m } .exit
    ret.pc = s.pc + 1 ∧ ret.frames = s.frames ∧ ret.regs .r0 = rs .r0 ∧
    ret.regs .r6 = s.regs .r6 ∧ ret.regs .r7 = s.regs .r7 ∧
    ret.regs .r8 = s.regs .r8 ∧ ret.regs .r9 = s.regs .r9 ∧ ret.regs .r10 = s.regs .r10 := by
  simp [step, branch, ok, Int.not_lt.mpr target, Nat.not_le.mpr depth, saveFrame, restore]

theorem run_zero (o : Oracle) (b : ByteArray) (s : State) : run o b 0 s = s := rfl

theorem run_halted (o : Oracle) (b : ByteArray) (n : Nat) (s : State) (h : stopped s) :
    run o b n s = s := by cases n <;> simp [run, h]

theorem run_succ (o : Oracle) (b : ByteArray) (n : Nat) (s : State) :
    run o b (n+1) s = run o b n (stepProgram o b s) := by
  rw [run]
  split
  next h => rw [show stepProgram o b s = s by simp [stepProgram, h], run_halted o b n s h]
  · rfl

theorem run_add (o : Oracle) (b : ByteArray) (m n : Nat) (s : State) :
    run o b (m+n) s = run o b n (run o b m s) := by
  induction m generalizing s with
  | zero => simp [run_zero]
  | succ m ih => rw [Nat.succ_add, run_succ, run_succ o b m, ih]

end Bpf.Semantics
