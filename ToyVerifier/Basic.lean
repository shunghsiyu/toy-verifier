def RegisterValue := BitVec 64
def RegisterID := Fin 11

structure MachineState where
  registers : RegisterID → RegisterValue
  pc : Nat

def ImmediateValue := BitVec 32

inductive Instruction where
  | MOVK (dst : RegisterID) (val : ImmediateValue)
  | MOVX (dst : RegisterID) (src : RegisterID)
  | ADDK (dst : RegisterID) (val : ImmediateValue)
  | ADDX (dst : RegisterID) (src : RegisterID)
  | SUBK (dst : RegisterID) (val : ImmediateValue)
  | SUBX (dst : RegisterID) (src : RegisterID)
