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
    dsimp [Instrumented.Shadow.Registers.get]
    intro h
    exact h
  case ADDK | SUBK =>
    dsimp [Verifier.instructionSafe, Instrumented.instructionSafe]
    dsimp [Verifier.Abstract.Registers.checkInit, Instrumented.Shadow.Registers.checkInit]
    dsimp [Instrumented.Shadow.Registers.get]
    intro h
    exact h
  case ADDX | SUBX =>
    dsimp [Verifier.instructionSafe, Instrumented.instructionSafe]
    dsimp [Verifier.Abstract.Registers.checkInit, Instrumented.Shadow.Registers.checkInit]
    dsimp [Instrumented.Shadow.Registers.get]
    intro h
    exact h

theorem soundness (p : Program) :
  Verifier.check p = Except.ok () →
  ∃ v, Instrumented.run p = Except.ok v := by
  sorry

end ToyVerifier.Soundness
