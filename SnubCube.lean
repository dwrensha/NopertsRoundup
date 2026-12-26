module

public import Nopert
public import SnubCube.Reduction
public import SnubCube.TreeSound
public import SnubCube.Certificates.All

namespace SnubCube

/-- The snub cube has no Rupert passage, even allowing a planar translation. -/
public theorem not_rupert : ¬ IsRupert vertices := by
  intro h
  obtain ⟨_,_,_,_,_,hq,hqp,hp,hx,hy,hz,pass⟩ := reduction h
  refine FD.no_passage ?_ hq hqp hp hx hy hz pass
  intro f hf
  interval_cases f
  · exact FD.root_0
  · exact FD.root_1
  · exact FD.root_2
  · exact FD.root_3
  · exact FD.root_4
  · exact FD.root_5

#print axioms not_rupert
run_cmd Nopert.checkAxioms ``not_rupert

end SnubCube
