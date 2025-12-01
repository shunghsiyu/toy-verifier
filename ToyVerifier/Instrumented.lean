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
    machine := { registers := fun _ => (BitVec.ofNat 64 0), pc := 0 }
  }
  -- Create a program with a BUG: "MOVX R0, R1" (Reading R1 before writing it!)
  let buggyProg : Program := #[
    .MOVX .R0 .R1
  ]
  (step emptyState buggyProg).isNone
)

end ToyVerifier.Instrumented
