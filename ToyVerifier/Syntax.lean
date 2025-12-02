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

def allRegs : List RegisterID := [.R0, .R1, .R2, .R3, .R4, .R5, .R6, .R7, .R8, .R9, .R10]

abbrev ImmediateValue := BitVec 32

inductive Instruction where
  | MOVK (dst : RegisterID) (val : ImmediateValue)
  | MOVX (dst : RegisterID) (src : RegisterID)
  | ADDK (dst : RegisterID) (val : ImmediateValue)
  | ADDX (dst : RegisterID) (src : RegisterID)
  | SUBK (dst : RegisterID) (val : ImmediateValue)
  | SUBX (dst : RegisterID) (src : RegisterID)

abbrev Program := Array Instruction
