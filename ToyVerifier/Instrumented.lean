-- This file contains the code for the "Reference Monitor"
import ToyVerifier.Machine

namespace ToyVerifier.Instrumented

inductive RegisterType where
| Uninitialized
| Initialized
deriving Repr, BEq

namespace Shadow

abbrev Registers := RegisterID → RegisterType

namespace Registers

def get (shadow : Shadow.Registers) (reg : RegisterID) : RegisterType :=
  shadow reg

def set (shadow : Shadow.Registers) (reg : RegisterID) (t : RegisterType) : Shadow.Registers :=
  fun (currentReg : RegisterID) =>
    if (currentReg == reg) then
      t
    else
      shadow currentReg

def checkInit (shadow : Shadow.Registers) (reg : RegisterID) : Except RegisterID Unit :=
  if shadow.get reg == .Uninitialized then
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

end Shadow

def instructionSafe (shadow : Shadow.Registers) (insn : Instruction) : Except RegisterID Unit :=
  match insn with
  | .MOVK _ _ => -- overwrites whatever value in target register, always safe
    Except.ok ()
  | .MOVX _ src => -- overwrites whatever value in target register, safe as long as the source register is not uninitialized
    shadow.checkInit src
  | .ADDK dst _ | .SUBK dst _ => -- dst value is first read to be added/subtracted with immediate, so it needs to be initialized
    shadow.checkInit dst
  | .ADDX dst src | .SUBX dst src => -- both src and dst are read to be added/subtracted together, so both should be initialized
    shadow.checkInit src *> shadow.checkInit dst

def stepInsn (shadow : Shadow.Registers) (insn : Instruction) : Shadow.Registers :=
  match insn with
  | .MOVK dst _ | .MOVX dst _
  | .ADDK dst _ | .ADDX dst _
  | .SUBK dst _ | .SUBX dst _ => shadow.set dst .Initialized

inductive Error where
| RegisterUninitialized (pc : Nat) (reg : RegisterID)
deriving Repr, BEq

structure State where
  shadow : Shadow.Registers
  machine : Machine.State
deriving BEq, Repr

def step (state : State) (prog : Program) : Except Error State :=
  match prog[state.machine.pc]? with
  | none => Except.ok state -- no more instruction to run
  | some insn => do
    instructionSafe state.shadow insn
      |> Except.mapError (fun reg => .RegisterUninitialized state.machine.pc reg)

    return {
      shadow := stepInsn state.shadow insn,
      machine := Machine.step state.machine prog,
    }

#guard (
  let emptyState : State := {
    shadow := fun _ => .Uninitialized,
    machine := Machine.initialState
  }
  -- Create a program with a BUG: "MOVX R0, R1" (Reading R1 before writing it!)
  let buggyProg : Program := #[
    .MOVX .R0 .R1
  ]
  match step emptyState buggyProg with
  | .error e => e == .RegisterUninitialized 0 .R1
  | _ => false
)

def runHelper (prog : Program) (current : State) (fuel : Nat) : Except Error State :=
  match fuel with
  | 0 => .ok current
  | n + 1 => do
    let next ← step current prog
    if next.machine.pc == current.machine.pc then
      return current
    else
      runHelper prog next n

def initialState : State := {
    shadow := fun _ => .Uninitialized,
    machine := Machine.initialState
}

def run (prog : Program) : Except Error Machine.RegisterValue := do
  let state ← runHelper prog initialState Machine.maxFuel
  if state.shadow.get .R0 == .Uninitialized then
    throw (.RegisterUninitialized state.machine.pc .R0)
  else
    return state.machine.registers.get .R0

#guard (
  -- Same bug, "MOVX R0, R1" (Reading R1 before writing it!)
  let buggyProg : Program := #[
    .MOVX .R0 .R1
  ]
  match run buggyProg with
  | .ok _ => false
  | .error e => e == .RegisterUninitialized 0 .R1
)

#guard (
  -- R0 is return but it is uninitialized
  let buggyProg : Program := #[
    .MOVK .R1 (7 : ImmediateValue)
  ]
  match run buggyProg with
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
  (run program).toOption == some 0x0000000000000009#64
)

end ToyVerifier.Instrumented
