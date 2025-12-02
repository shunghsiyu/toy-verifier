import ToyVerifier.Syntax
import ToyVerifier.Types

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

structure State where
  registers : Abstract.Registers
  pc : Nat
deriving Repr, BEq

end ToyVerifier.Verifier
