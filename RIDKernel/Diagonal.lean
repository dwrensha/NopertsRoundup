module
public import RID.Contact.Sound
public import Icosahedral.Contact.ToExpr
public meta import Icosahedral.Contact.ToExpr
public meta import RID.Contact.Plan

namespace Icosahedral.RID
open Icosahedral.Contact

set_option maxHeartbeats 0
set_option maxRecDepth 100000

@[expose] public def diagonalTable : List (Test I) := eval% tests .diagonal
public theorem diagonalTable_eq : diagonalTable = tests .diagonal := by rfl

end Icosahedral.RID
