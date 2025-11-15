abbrev RegisterValue := BitVec 64
abbrev RegisterID := Fin 11
abbrev Registers := RegisterID → RegisterValue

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

def stepInsn (registers : Registers) (insn : Instruction) : Registers :=
  sorry

abbrev Program := Array Instruction

def step (state : MachineState) (prog : Program) : MachineState :=
  match (prog[state.pc]? : Option Instruction) with
  | some (insn : Instruction) =>
    let registers : Registers := stepInsn state.registers insn
    { registers := registers, pc := state.pc + 1 }
  | none => state
