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
