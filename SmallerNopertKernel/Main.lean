module
public import SmallerNopert.RID.Standard
public import SmallerNopert.RID.Bridge
public import SmallerNopertKernel.Diagonal
public import SmallerNopertKernel.Upper
public import SmallerNopertKernel.Lower
public import SmallerNopert.PolyhedronStatement
public import SmallerNopert.Separation.Sound
public import SmallerNopertKernel.All

public section
namespace SmallerNopert.CompleteProof

theorem candidate_nonRupert : ¬ IsRupert vertices := by
  apply Sep.nonRupert (RID.patch_sound RID.diagonal_checked RID.lower_checked RID.upper_checked)
  · intro f hf
    interval_cases f
    · exact root_0
    · exact root_1
    · exact root_2
    · exact root_3
    · exact root_4
    · exact root_5
  · intro f hf j hj
    interval_cases f <;> interval_cases j
    · exact root_6
    · exact root_7
    · exact root_8
    · exact root_9
    · exact root_10
    · exact root_11
    · exact root_12
    · exact root_13
    · exact root_14
    · exact root_15
    · exact root_16
    · exact root_17
    · exact root_18
    · exact root_19
    · exact root_20
    · exact root_21
    · exact root_22
    · exact root_23
    · exact root_24
    · exact root_25

/-- The standard rhombicosidodecahedron has no Rupert passage. -/
theorem regularRID_nonRupert : ¬ IsRupert RID.regularRID :=
  RID.standard_of_table candidate_nonRupert

theorem exists_nonRupert : ExistsNonRupertPolyhedron :=
  exists_nonRupert_of_hull candidate_nonRupert
#print axioms regularRID_nonRupert
#print axioms candidate_nonRupert
#print axioms exists_nonRupert
end SmallerNopert.CompleteProof
end
