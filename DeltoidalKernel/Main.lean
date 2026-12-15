module
public import Deltoidal.Sound
public import DeltoidalKernel.All
public import DeltoidalKernel.Chart0
public import DeltoidalKernel.Chart1
public import DeltoidalKernel.Chart2
public import DeltoidalKernel.Chart3
public import DeltoidalKernel.Chart4
public import DeltoidalKernel.Chart5
public import DeltoidalKernel.Chart6
public import DeltoidalKernel.Chart7
public import DeltoidalKernel.Chart8
public import DeltoidalKernel.Chart9
public import DeltoidalKernel.Chart10
public import DeltoidalKernel.Chart11

public section
namespace SmallerNopert.DH
open CompleteProof

/-- The deltoidal hexecontahedron has no Rupert passage. -/
theorem deltoidalHexecontahedron_not_rupert : ¬ IsRupert deltoidalHexecontahedron := by
  apply sound
  · intro m hm
    interval_cases m
    · exact Local.checked0
    · exact Local.checked1
    · exact Local.checked2
    · exact Local.checked3
    · exact Local.checked4
    · exact Local.checked5
    · exact Local.checked6
    · exact Local.checked7
    · exact Local.checked8
    · exact Local.checked9
    · exact Local.checked10
    · exact Local.checked11
  · intro f hf
    interval_cases f
    · exact root_0
    · exact root_1
    · exact root_2
    · exact root_3
    · exact root_4
    · exact root_5

#print axioms deltoidalHexecontahedron_not_rupert

end SmallerNopert.DH
end
