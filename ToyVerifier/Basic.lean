inductive RegisterID where
| R0
| R1
| R2
| R3
| R4
| R5
| R6
| R7
| R8
| R9
| R10
deriving BEq, Repr

abbrev RegisterValue := BitVec 64
abbrev Registers := RegisterID → RegisterValue

def get_reg (regs : Registers) (id : RegisterID) :=
  regs id

def set_reg (regs : Registers) (id : RegisterID) (val : RegisterValue) : Registers :=
  fun (currentID : RegisterID) =>
    if currentID == id then
      val
    else
      regs currentID

#guard get_reg (set_reg (fun _ => (BitVec.ofNat 64 0)) RegisterID.R0 (BitVec.ofNat 64 7)) RegisterID.R0 == 0x0000000000000007#64

structure MachineState where
  registers : RegisterID → RegisterValue
  pc : Nat

abbrev ImmediateValue := BitVec 32

inductive Instruction where
  | MOVK (dst : RegisterID) (val : ImmediateValue)
  | MOVX (dst : RegisterID) (src : RegisterID)
  | ADDK (dst : RegisterID) (val : ImmediateValue)
  | ADDX (dst : RegisterID) (src : RegisterID)
  | SUBK (dst : RegisterID) (val : ImmediateValue)
  | SUBX (dst : RegisterID) (src : RegisterID)

def stepInsn (regs : Registers) (insn : Instruction) : Registers :=
  match insn with
  | .MOVK dst val => set_reg regs dst (val.signExtend 64)
  | .MOVX dst src => set_reg regs dst (get_reg regs src)
  | .ADDK dst val => set_reg regs dst (get_reg regs dst + val.signExtend 64)
  | .ADDX dst src => set_reg regs dst (get_reg regs dst + get_reg regs src)
  | .SUBK dst val => set_reg regs dst (get_reg regs dst - val.signExtend 64)
  | .SUBX dst src => set_reg regs dst (get_reg regs dst - get_reg regs src)

#guard (
  let newRegs : Registers := stepInsn (fun _ => 0) (Instruction.MOVK RegisterID.R0 7)
  get_reg newRegs RegisterID.R0 == 0x0000000000000007#64
)

abbrev Program := Array Instruction

def step (state : MachineState) (prog : Program) : MachineState :=
  match (prog[state.pc]? : Option Instruction) with
  | some insn =>
    let registers : Registers := stepInsn state.registers insn
    { registers := registers, pc := state.pc + 1 }
  | none => state

#guard (
  let registers : Registers := fun _ => (BitVec.ofNat 64 0)
  let initialState : MachineState := {
    registers := registers,
    pc := 0,
  }
  let program : Program := #[
    Instruction.MOVK RegisterID.R0 (7 : ImmediateValue),
  ]
  let newState : MachineState := step initialState program
  get_reg newState.registers RegisterID.R0 == 0x0000000000000007#64
)

def runHelper (prog : Program) (currentState : MachineState) (fuel : Nat) : MachineState :=
  match fuel with
  | 0 => currentState
  | n + 1 =>
    let newState : MachineState := step currentState prog
    if currentState.pc == newState.pc then -- no advancement mean halted
      currentState
    else
      runHelper prog newState n

def run (prog : Program) : RegisterValue :=
  let initialState : MachineState := {
    registers := fun _ => (BitVec.ofNat 64 0),
    pc := 0,
  }
  let maxFuel : Nat := 1000
  let finalState : MachineState := runHelper prog initialState maxFuel
  finalState.registers RegisterID.R0

#guard (
  let program : Program := #[
    Instruction.MOVK RegisterID.R0 (7 : ImmediateValue),
    Instruction.MOVK RegisterID.R1 (3 : ImmediateValue),
    Instruction.SUBK RegisterID.R1 (1 : ImmediateValue),
    Instruction.ADDX RegisterID.R0 RegisterID.R1,
  ]
  run program == 0x0000000000000009#64
)
