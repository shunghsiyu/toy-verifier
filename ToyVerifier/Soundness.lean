import ToyVerifier.Instrumented
import ToyVerifier.Verifier

namespace ToyVerifier.Soundness


theorem instructionSafe_consistent (regs : RegisterID → RegisterType) (insn : Instruction) :
  Verifier.instructionSafe regs insn = Except.ok () →
  Instrumented.instructionSafe regs insn = Except.ok () := by
  cases insn
  case MOVK =>
    dsimp [Verifier.instructionSafe, Instrumented.instructionSafe]
    intro h
    rfl
  case MOVX =>
    dsimp [Verifier.instructionSafe, Instrumented.instructionSafe]
    dsimp [Verifier.Abstract.Registers.checkInit, Instrumented.Shadow.Registers.checkInit]
    intro h
    exact h
  case ADDK | SUBK =>
    dsimp [Verifier.instructionSafe, Instrumented.instructionSafe]
    dsimp [Verifier.Abstract.Registers.checkInit, Instrumented.Shadow.Registers.checkInit]
    intro h
    exact h
  case ADDX | SUBX =>
    dsimp [Verifier.instructionSafe, Instrumented.instructionSafe]
    dsimp [Verifier.Abstract.Registers.checkInit, Instrumented.Shadow.Registers.checkInit]
    intro h
    exact h

theorem stepInsn_consistent :
  Verifier.stepInsn = Instrumented.stepInsn := by
  funext regs insn
  cases insn
  case MOVK | MOVX | ADDK | SUBK | ADDX | SUBX =>
    dsimp [Verifier.stepInsn, Instrumented.stepInsn]
    rfl

def Consistent (v : Verifier.State) (i : Instrumented.State) : Prop :=
  v.pc = i.machine.pc ∧ v.registers = i.shadow

theorem step_consistent (prog : Program) (v : Verifier.State) (i : Instrumented.State) :
  Consistent v i →
  ∀ vNext, Verifier.step v prog = Except.ok vNext →
  ∃ iNext, Instrumented.step i prog = Except.ok iNext ∧ Consistent vNext iNext := by
  intro h_cons
  intro vNext
  intro h_v_step
  have h_pc_same : v.pc = i.machine.pc := h_cons.left
  have h_regs_same : v.registers = i.shadow := h_cons.right
  -- We need to look inside step. It depends on looking up the instruction.
  -- Since v and i are Consistent, v.pc = i.machine.pc.
  -- Let's define the lookup result.
  cases h_vlookup : prog[v.pc]? with
  | none =>
    -- Case 1: Program Halted (None)
    simp [Verifier.step, h_vlookup] at h_v_step
    rw [←h_v_step]
    exists i
    constructor
    . simp [Instrumented.step]
      rw [←h_pc_same]
      simp [h_vlookup]
    . exact h_cons
  | some insn =>
    -- Case 2: Instruction Found (Some)
    simp [Verifier.step, h_vlookup] at h_v_step
    cases h_safe : Verifier.instructionSafe v.registers insn with
    | error =>
      -- Cannot happen, we already know that "Verifier.step v prog = Except.ok vNext", so there is no way that Verifier.instructionSafe failed
      simp [h_safe] at h_v_step
      simp [Except.mapError] at h_v_step
      simp [Functor.map] at h_v_step
      dsimp [Except.map] at h_v_step
      injection h_v_step
    | ok =>
      simp [h_safe] at h_v_step
      simp [Except.mapError] at h_v_step
      simp [Functor.map, Except.map] at h_v_step
      rw [←h_v_step]
      exists {
        shadow := Instrumented.stepInsn i.shadow insn,
        machine := Machine.step i.machine prog,
      }
      constructor
      . simp [Instrumented.step]
        rw [←h_pc_same]
        simp [h_vlookup]
        simp [Except.mapError]
        have h_i_safe : Instrumented.instructionSafe i.shadow insn = Except.ok () := by
          apply instructionSafe_consistent
          rw [←h_regs_same]
          exact h_safe
        simp [h_i_safe]
        simp [Functor.map]
        simp [Except.map]
      . simp [Machine.step]
        rw [←h_pc_same]
        simp [h_vlookup]
        simp [stepInsn_consistent]
        simp [Consistent]
        rw [←h_regs_same]

theorem helperCheck_sound (p : Program) (v : Verifier.State) (i : Instrumented.State) (fuel : Nat) :
  Consistent v i →
  ∀ vNext, Verifier.checkHelper p v fuel = Except.ok vNext →
  ∃ iNext, Instrumented.runHelper p i fuel = Except.ok iNext ∧ Consistent vNext iNext := by
  intro h_cons
  intro v_final
  intro h_v_checkHelper
  induction fuel generalizing v i with
  | zero =>
    simp [Verifier.checkHelper] at h_v_checkHelper
    exists i
    simp [Instrumented.runHelper]
    rw [←h_v_checkHelper]
    exact h_cons
  | succ n ih =>
    simp [Verifier.checkHelper] at h_v_checkHelper
    cases h_v_step : Verifier.step v p with
    | error =>
      simp [h_v_step] at h_v_checkHelper
      simp [bind] at h_v_checkHelper
      dsimp [Except.bind] at h_v_checkHelper
      injection h_v_checkHelper
    | ok v_one_step =>
      simp [h_v_step] at h_v_checkHelper
      simp [bind] at h_v_checkHelper
      simp [Except.bind] at h_v_checkHelper
      by_cases h_pc_change : v_one_step.pc ≠ v.pc
      . simp [h_pc_change] at h_v_checkHelper
        have h_step := step_consistent p v i h_cons v_one_step h_v_step
        rcases h_step with ⟨i_one_step, h_i_step_ok, h_cons_next⟩
        have h_rec := ih v_one_step i_one_step h_cons_next h_v_checkHelper
        rcases h_rec with ⟨i_final, h_i_rec_ok, h_cons_final⟩
        exists i_final
        simp [Instrumented.runHelper]
        simp [h_i_step_ok]
        simp [bind]
        simp [Except.bind]
        have h_i_pc_change : i_one_step.machine.pc ≠ i.machine.pc := by
          rw [←h_cons_next.left]
          rw [←h_cons.left]
          exact h_pc_change
        simp [h_i_pc_change]
        constructor
        . exact h_i_rec_ok
        . exact h_cons_final
      . have h_pc_eq : v_one_step.pc = v.pc := by
          cases Classical.em (v_one_step.pc = v.pc) with
          | inl h_is_eq => exact h_is_eq
          | inr h_is_not_eq => exact False.elim (h_pc_change h_is_not_eq)
        simp [h_pc_eq] at h_v_checkHelper
        injection h_v_checkHelper with h_v_eq_v_final
        subst h_v_eq_v_final
        exists i
        constructor
        . simp [Instrumented.runHelper]
          have h_step := step_consistent p v i h_cons v_one_step h_v_step
          rcases h_step with ⟨i_one_step, h_i_step_ok, h_cons_next⟩
          simp [h_i_step_ok]
          simp [bind, Except.bind]
          have h_i_pc_same : i_one_step.machine.pc = i.machine.pc := by
            rw [←h_cons_next.left]
            rw [←h_cons.left]
            exact h_pc_eq
          simp [h_i_pc_same]
          rfl
        . exact h_cons

theorem soundness (p : Program) :
  Verifier.check p = Except.ok () →
  ∃ v, Instrumented.run p = Except.ok v := by
  have h_init_consistent : Consistent Verifier.initialState Instrumented.initialState := by
    simp [Verifier.initialState, Instrumented.initialState, Machine.initialState]
    constructor
    . simp
    . simp
  simp [Verifier.check]
  cases h_checkHelper_ok : Verifier.checkHelper p Verifier.initialState Machine.maxFuel with
  | error =>
    -- impossible, because checkHelper can't fail when check suceeded
    simp [bind]
    simp [Except.bind]
  | ok v =>
    simp [bind]
    simp [Except.bind]
    have h_run_ok := helperCheck_sound p Verifier.initialState Instrumented.initialState Machine.maxFuel h_init_consistent v h_checkHelper_ok
    rcases h_run_ok with ⟨i, h_i_run_ok, h_cons⟩
    cases h_r0_check : v.registers.get RegisterID.R0 with
    | Uninitialized => sorry
    | Initialized => sorry

end ToyVerifier.Soundness
