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

end ToyVerifier.Instrumented
