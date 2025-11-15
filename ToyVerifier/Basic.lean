def RegisterValue := BitVec 64
def RegisterID := Fin 11

structure MachineState where
  registers : RegisterID → RegisterValue
  pc : Nat
