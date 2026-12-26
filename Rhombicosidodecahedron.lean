module

public import Nopert
public import Rhombicosidodecahedron.Certificates.Main

namespace Rhombicosidodecahedron

/-- Standard coordinates with edge length two. -/
public noncomputable abbrev vertices := Icosahedral.RID.regularRID

public theorem card_vertices : vertices.card = 60 :=
  Icosahedral.RID.card_regularRID

public theorem not_rupert : ¬ IsRupert vertices :=
  Icosahedral.RID.CompleteProof.regularRID_nonRupert

#print axioms not_rupert
run_cmd Nopert.checkAxioms ``not_rupert

end Rhombicosidodecahedron
