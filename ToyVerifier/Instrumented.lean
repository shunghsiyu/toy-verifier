-- This file contains the code for the "Reference Monitor"
import ToyVerifier.Interpreter

namespace ToyVerifier.Instrumented

inductive RegisterType where
| Uninitialized
| Initialized
deriving Repr, BEq

namespace Shadow

abbrev Registers := RegisterID → RegisterType

namespace Registers

def get (regFile : Shadow.Registers) (reg : RegisterID) : RegisterType :=
  regFile reg

def set (regFile : Shadow.Registers) (reg : RegisterID) (t : RegisterType) : Shadow.Registers :=
  fun (currentReg : RegisterID) =>
    if (currentReg == reg) then
      t
    else
      regFile currentReg

end Registers

end Shadow

def instructionSafe (shadow : Shadow.Registers) (insn : Instruction) : Bool :=
  match insn with
  | .MOVK _ _ =>
    -- overwrites whatever value in target register, always safe
    true
  | .MOVX _ src =>
    -- overwrites whatever value in target register, safe as long as the source register is not uninitialized
    shadow src != .Uninitialized
  | .ADDK dst _ | .SUBK dst _ =>
    -- dst value is first read to be added/subtracted with immediate, so it needs to be initialized
    shadow dst != .Uninitialized
  | .ADDX dst src | .SUBX dst src =>
    -- both src and dst are read to be added/subtracted together, so both should be initialized
    shadow dst != .Uninitialized && shadow src != .Uninitialized

def stepInsn (shadow : Shadow.Registers) (insn : Instruction) : Shadow.Registers :=
  match insn with
  | .MOVK dst _ | .MOVX dst _
  | .ADDK dst _ | .ADDX dst _
  | .SUBK dst _ | .SUBX dst _ => shadow.set dst .Initialized

structure State where
  shadow : Shadow.Registers
  machine : Interpreter.MachineState

def step (state : State) (prog : Program) : Option State :=
  match prog[state.machine.pc]? with
  | none => some state -- no more instruction to run
  | some insn =>
    if instructionSafe state.shadow insn then
      some {
        shadow := stepInsn state.shadow insn
        machine := Interpreter.step state.machine prog
      }
    else
      none -- unsafe instruction

#guard (
  -- Helper to create a blank state (all concrete regs 0, all shadow regs Uninitialized)
  let emptyState : State := {
    shadow := fun _ => .Uninitialized,
    machine := Interpreter.initialState
  }
  -- Create a program with a BUG: "MOVX R0, R1" (Reading R1 before writing it!)
  let buggyProg : Program := #[
    .MOVX .R0 .R1
  ]
  (step emptyState buggyProg).isNone
)

def runHelper (prog : Program) (currentState : State) (fuel : Nat) : Option State :=
  match fuel with
  | 0 => some currentState
  | n + 1 =>
    match step currentState prog with
    | none => none
    | some state =>
      if state.machine.pc == currentState.machine.pc then
        some currentState
      else
        runHelper prog state n

def initialState : State := {
    shadow := fun _ => .Uninitialized,
    machine := Interpreter.initialState
}

def run (prog : Program) : Option Interpreter.RegisterValue :=
  match runHelper prog initialState Interpreter.maxFuel with
  | none => none
  | some state =>
    if state.shadow.get .R0 == .Uninitialized then
      none -- can't return R0 if it hasn't been set
    else
      some (Interpreter.get_reg state.machine.registers .R0)

#guard (
  -- Same bug, "MOVX R0, R1" (Reading R1 before writing it!)
  let buggyProg : Program := #[
    .MOVX .R0 .R1
  ]
  (run buggyProg).isNone
)

#guard (
  -- R0 is return but it is uninitialized
  let buggyProg : Program := #[
    .MOVK .R1 (7 : ImmediateValue)
  ]
  (run buggyProg).isNone
)

#guard (
  -- Valid program with some calculations
  let program : Program := #[
    Instruction.MOVK RegisterID.R0 (7 : ImmediateValue),
    Instruction.MOVK RegisterID.R1 (3 : ImmediateValue),
    Instruction.SUBK RegisterID.R1 (1 : ImmediateValue),
    Instruction.ADDX RegisterID.R0 RegisterID.R1,
  ]
  run program == some 0x0000000000000009#64
)

end ToyVerifier.Instrumented
