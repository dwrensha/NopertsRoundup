module
public import SmallerNopert.RID.Sound
public import SmallerNopert.RID.Decode
public meta import SmallerNopert.RID.Decode
namespace SmallerNopert.RID

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def table : List (Test I) := eval% tests .upper
private theorem table_eq : table = tests .upper := by rfl

private theorem piece0 : Certified .upper (root 1 true (-3)) := by
  refine ⟨eval% tree .upper 0, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece1 : Certified .upper (root 1 true (-1)) := by
  refine ⟨eval% tree .upper 1, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece2 : Certified .upper (root 1 true (0)) := by
  refine ⟨eval% tree .upper 2, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece3 : Certified .upper (root 3 true (-3)) := by
  refine ⟨eval% tree .upper 3, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece4 : Certified .upper (root 3 true (-1)) := by
  refine ⟨eval% tree .upper 4, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece5 : Certified .upper (root 3 true (0)) := by
  refine ⟨eval% tree .upper 5, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece6 : Certified .upper (root 3 false (-3)) := by
  refine ⟨eval% tree .upper 6, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece7 : Certified .upper (root 3 false (-1)) := by
  refine ⟨eval% tree .upper 7, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece8 : Certified .upper (root 3 false (0)) := by
  refine ⟨eval% tree .upper 8, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece9 : Certified .upper (root 4 true (-3)) := by
  refine ⟨eval% tree .upper 9, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece10 : Certified .upper (root 4 true (-1)) := by
  refine ⟨eval% tree .upper 10, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece11 : Certified .upper (root 4 true (0)) := by
  refine ⟨eval% tree .upper 11, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece12 : Certified .upper (root 4 false (-3)) := by
  refine ⟨eval% tree .upper 12, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece13 : Certified .upper (root 4 false (-1)) := by
  refine ⟨eval% tree .upper 13, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece14 : Certified .upper (root 4 false (0)) := by
  refine ⟨eval% tree .upper 14, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece15 : Certified .upper (root 5 true (-3)) := by
  refine ⟨eval% tree .upper 15, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece16 : Certified .upper (root 5 true (-1)) := by
  refine ⟨eval% tree .upper 16, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece17 : Certified .upper (root 5 true (0)) := by
  refine ⟨eval% tree .upper 17, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece18 : Certified .upper (root 5 false (-3)) := by
  refine ⟨eval% tree .upper 18, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece19 : Certified .upper (root 5 false (-1)) := by
  refine ⟨eval% tree .upper 19, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece20 : Certified .upper (root 5 false (0)) := by
  refine ⟨eval% tree .upper 20, ?_⟩
  rw [← table_eq]
  decide +kernel

public theorem upper_checked : Complete .upper := by
  simp only [Complete,plans,plans2,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨piece0, piece1, piece2, piece3, piece4,
    piece5, piece6, piece7, piece8, piece9,
    piece10, piece11, piece12, piece13, piece14,
    piece15, piece16, piece17, piece18, piece19,
    piece20⟩

end SmallerNopert.RID
