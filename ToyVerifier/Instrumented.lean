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

structure InstrumentedState where
  shadowRegisters : Shadow.Registers
  state : MachineState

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

end ToyVerifier.Instrumented
