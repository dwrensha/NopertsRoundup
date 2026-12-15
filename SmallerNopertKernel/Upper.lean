module
public import SmallerNopert.RID.Sound
public import SmallerNopert.RID.Decode
public meta import SmallerNopert.RID.Decode
namespace SmallerNopert.RID

set_option maxHeartbeats 0
set_option maxRecDepth 100000

@[expose] public def upperTable : List (Test I) := eval% tests .upper
public theorem upperTable_eq : upperTable = tests .upper := by rfl

end SmallerNopert.RID
