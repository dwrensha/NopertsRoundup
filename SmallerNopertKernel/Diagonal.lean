module
public import SmallerNopert.RID.Sound
public import SmallerNopert.RID.Decode
public meta import SmallerNopert.RID.Decode
namespace SmallerNopert.RID

set_option maxHeartbeats 0
set_option maxRecDepth 100000

@[expose] public def diagonalTable : List (Test I) := eval% tests .diagonal
public theorem diagonalTable_eq : diagonalTable = tests .diagonal := by rfl

end SmallerNopert.RID
