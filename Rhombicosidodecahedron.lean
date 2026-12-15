module

public import Nopert
public import SmallerNopertKernel.Main

namespace Rhombicosidodecahedron

/-- Standard coordinates with edge length two. -/
public noncomputable abbrev vertices := SmallerNopert.RID.regularRID

public theorem card_vertices : vertices.card = 60 :=
  SmallerNopert.RID.card_regularRID

public theorem not_rupert : ¬ IsRupert vertices :=
  SmallerNopert.CompleteProof.regularRID_nonRupert

#print axioms not_rupert
run_cmd Nopert.checkAxioms ``not_rupert

end Rhombicosidodecahedron
