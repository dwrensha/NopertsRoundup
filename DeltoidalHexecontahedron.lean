module

public import Nopert
public import DeltoidalKernel.Main

namespace DeltoidalHexecontahedron

/-- The signed cyclic permutations of McCooey's five generators. -/
public noncomputable abbrev vertices := SmallerNopert.DH.deltoidalHexecontahedron

public theorem card_vertices : vertices.card = 62 :=
  SmallerNopert.DH.card_deltoidalHexecontahedron

public theorem not_rupert : ¬ IsRupert vertices :=
  SmallerNopert.DH.deltoidalHexecontahedron_not_rupert

#print axioms not_rupert
run_cmd Nopert.checkAxioms ``not_rupert

end DeltoidalHexecontahedron
