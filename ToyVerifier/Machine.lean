import ToyVerifier.Syntax

namespace ToyVerifier.Machine

abbrev RegisterValue := BitVec 64
abbrev Registers := RegisterID → RegisterValue

namespace Registers

def get (regs : Registers) (id : RegisterID) :=
  regs id

def set (regs : Registers) (id : RegisterID) (val : RegisterValue) : Registers :=
  fun (currentID : RegisterID) =>
    if currentID == id then
      val
    else
      regs currentID

instance : BEq Registers where
  beq r1 r2 := allRegs.all (fun reg => r1 reg == r2 reg)

def dump (regs : Registers) : List (RegisterID × RegisterValue) :=
  allRegs.map (fun r => (r, regs r))

instance : Repr Registers where
  reprPrec r prec :=
    reprPrec (dump r) prec

end Registers

#guard Registers.get (Registers.set (fun _ => (BitVec.ofNat 64 0)) RegisterID.R0 (BitVec.ofNat 64 7)) RegisterID.R0 == 0x0000000000000007#64

structure State where
  registers : Registers
  pc : Nat
deriving BEq, Repr

def stepInsn (regs : Registers) (insn : Instruction) : Registers :=
  match insn with
  | .MOVK dst val => regs.set dst (val.signExtend 64)
  | .MOVX dst src => regs.set dst (regs.get src)
  | .ADDK dst val => regs.set dst (regs.get dst + val.signExtend 64)
  | .ADDX dst src => regs.set dst (regs.get dst + regs.get src)
  | .SUBK dst val => regs.set dst (regs.get dst - val.signExtend 64)
  | .SUBX dst src => regs.set dst (regs.get dst - regs.get src)

#guard (
  let newRegs : Registers := stepInsn (fun _ => 0) (Instruction.MOVK RegisterID.R0 7)
  newRegs.get .R0 == 0x0000000000000007#64
)

def step (state : State) (prog : Program) : State :=
  match (prog[state.pc]? : Option Instruction) with
  | some insn =>
    let registers : Registers := stepInsn state.registers insn
    { registers := registers, pc := state.pc + 1 }
  | none => state

#guard (
  let registers : Registers := fun _ => (BitVec.ofNat 64 0)
  let initialState : State := {
    registers := registers,
    pc := 0,
  }
  let program : Program := #[
    .MOVK .R0 (7 : ImmediateValue),
  ]
  let newState : State := step initialState program
  newState.registers.get .R0 == 0x0000000000000007#64
)

def runHelper (prog : Program) (currentState : State) (fuel : Nat) : State :=
  match fuel with
  | 0 => currentState
  | n + 1 =>
    let newState : State := step currentState prog
    if currentState.pc == newState.pc then -- no advancement mean halted
      currentState
    else
      runHelper prog newState n

def initialState : State := {
  registers := fun _ => (BitVec.ofNat 64 0),
  pc := 0,
}

def maxFuel : Nat := 1000

def run (prog : Program) : RegisterValue :=
  let finalState : State := runHelper prog initialState maxFuel
  finalState.registers .R0

#guard (
  let program : Program := #[
    .MOVK .R0 (7 : ImmediateValue),
    .MOVK .R1 (3 : ImmediateValue),
    .SUBK .R1 (1 : ImmediateValue),
    .ADDX .R0 RegisterID.R1,
  ]
  run program == 0x0000000000000009#64
)

end ToyVerifier.Machine
