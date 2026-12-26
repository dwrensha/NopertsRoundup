module

public import Nopert
public import DeltoidalHexecontahedron.Certificates.Main

namespace DeltoidalHexecontahedron

/-- The signed cyclic permutations of McCooey's five generators. -/
public noncomputable abbrev vertices := Icosahedral.DH.deltoidalHexecontahedron

public theorem card_vertices : vertices.card = 62 :=
  Icosahedral.DH.card_deltoidalHexecontahedron

public theorem not_rupert : ¬ IsRupert vertices :=
  Icosahedral.DH.deltoidalHexecontahedron_not_rupert

#print axioms not_rupert
run_cmd Nopert.checkAxioms ``not_rupert

end DeltoidalHexecontahedron
