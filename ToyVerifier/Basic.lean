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

abbrev Program := Array Instruction

def step (state : MachineState) (prog : Program) : MachineState :=
  match (prog[state.pc]? : Option Instruction) with
  | some insn =>
    let registers : Registers := stepInsn state.registers insn
    { registers := registers, pc := state.pc + 1 }
  | none => state
