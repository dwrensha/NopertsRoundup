module

public import Nopert
public import PentagonalHexecontahedron.Faces
public import PentagonalHexecontahedron.Certificates.All

namespace PentagonalHexecontahedron

public theorem not_rupert : ¬ IsRupert vertices := by
  apply IcoChiral.exclude symmetry (IcoChiral.lists_image vertex) grid_valid close
  intro f hf
  interval_cases f
  · exact root_0
  · exact root_1
  · exact root_2
  · exact root_3
  · exact root_4
  · exact root_5

#print axioms not_rupert
run_cmd Nopert.checkAxioms ``not_rupert

end PentagonalHexecontahedron
