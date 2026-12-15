module
public import SmallerNopert.RID.Sound
public import SmallerNopert.RID.Decode
public meta import SmallerNopert.RID.Decode
namespace SmallerNopert.RID

set_option maxHeartbeats 0
set_option maxRecDepth 100000

@[expose] public def lowerTable : List (Test I) := eval% tests .lower
public theorem lowerTable_eq : lowerTable = tests .lower := by rfl

end SmallerNopert.RID
