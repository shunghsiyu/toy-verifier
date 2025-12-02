import ToyVerifier.Machine
import ToyVerifier.Types
import ToyVerifier.Syntax

namespace ToyVerifier.Verifier

namespace Abstract

abbrev Registers := RegisterID → RegisterType

namespace Registers

def get (regs : Registers) (reg : RegisterID) : RegisterType :=
  regs reg

def set (regs : Registers) (reg : RegisterID) (t : RegisterType) : Registers :=
  fun (current : RegisterID) =>
    if (current == reg) then
      t
    else
      regs current

def checkInit (regs : Registers) (reg : RegisterID) : Except RegisterID Unit :=
  if regs reg == .Uninitialized then
    Except.error reg
  else
    Except.ok ()

instance : BEq Registers where
  beq r1 r2 := allRegs.all (fun reg => r1.get reg == r2.get reg)

def dump (regs : Registers) : List (RegisterID × RegisterType) :=
  allRegs.map (fun r => (r, regs r))

instance : Repr Registers where
  reprPrec r prec :=
    reprPrec (dump r) prec

end Registers

end Abstract

def instructionSafe (regs : Abstract.Registers) (insn : Instruction) : Except RegisterID Unit :=
  match insn with
  | .MOVK _ _ => -- overwrites whatever value in target register, always safe
    Except.ok ()
  | .MOVX _ src => -- overwrites whatever value in target register, safe as long as the source register is not uninitialized
    regs.checkInit src
  | .ADDK dst _ | .SUBK dst _ => -- dst value is first read to be added/subtracted with immediate, so it needs to be initialized
    regs.checkInit dst
  | .ADDX dst src | .SUBX dst src => -- both src and dst are read to be added/subtracted together, so both should be initialized
    regs.checkInit src *> regs.checkInit dst

def stepInsn (regs : Abstract.Registers) (insn : Instruction) : Abstract.Registers :=
  match insn with
  | .MOVK dst _ | .MOVX dst _
  | .ADDK dst _ | .ADDX dst _
  | .SUBK dst _ | .SUBX dst _ => regs.set dst .Initialized

inductive Error where
| RegisterUninitialized (pc : Nat) (reg : RegisterID)
deriving Repr, BEq

structure State where
  registers : Abstract.Registers
  pc : Nat
deriving Repr, BEq

def step (state : State) (prog : Program) : Except Error State :=
  match prog[state.pc]? with
  | none => Except.ok state -- no more instruction to run
  | some insn => do
    instructionSafe state.registers insn
      |> Except.mapError (fun reg => .RegisterUninitialized state.pc reg)

    return {
      registers := stepInsn state.registers insn,
      pc := state.pc + 1,
    }

#guard (
  let emptyState : State := {
    registers := fun _ => .Uninitialized,
    pc := 0
  }
  -- Create a program with a BUG: "MOVX R0, R1" (Reading R1 before writing it!)
  let buggyProg : Program := #[
    .MOVX .R0 .R1
  ]
  match step emptyState buggyProg with
  | .error e => e == .RegisterUninitialized 0 .R1
  | _ => false
)

def checkHelper (prog : Program) (current : State) (fuel : Nat) : Except Error State :=
  match fuel with
  | 0 => Except.ok current
  | n + 1 => do
    let next ← step current prog
    if next.pc == current.pc then
      return current
    else
      checkHelper prog next n

def initialState : State := {
  registers := fun _ => .Uninitialized,
  pc := 0
}

def check (prog : Program) : Except Error Unit := do
  let state ← checkHelper prog initialState Machine.maxFuel
  if state.registers.get .R0 == .Uninitialized then
    throw (.RegisterUninitialized state.pc .R0)
  else
    return

#guard (
  -- Same bug, "MOVX R0, R1" (Reading R1 before writing it!)
  let buggyProg : Program := #[
    .MOVX .R0 .R1
  ]
  match check buggyProg with
  | .ok _ => false
  | .error e => e == .RegisterUninitialized 0 .R1
)

#guard (
  -- R0 is return but it is uninitialized
  let buggyProg : Program := #[
    .MOVK .R1 (7 : ImmediateValue)
  ]
  match check buggyProg with
  | .ok _ => false
  | .error e => e == .RegisterUninitialized 1 .R0
)

#guard (
  -- Valid program with some calculations
  let program : Program := #[
    Instruction.MOVK RegisterID.R0 (7 : ImmediateValue),
    Instruction.MOVK RegisterID.R1 (3 : ImmediateValue),
    Instruction.SUBK RegisterID.R1 (1 : ImmediateValue),
    Instruction.ADDX RegisterID.R0 RegisterID.R1,
  ]
  (check program).isOk
)

end ToyVerifier.Verifier
