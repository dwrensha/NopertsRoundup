module
public import SmallerNopert.RID.Sound
public import SmallerNopert.RID.Decode
public meta import SmallerNopert.RID.Decode
namespace SmallerNopert.RID

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def table : List (Test I) := eval% tests .lower
private theorem table_eq : table = tests .lower := by rfl

private theorem piece0 : Certified .lower (root 1 true (-3)) := by
  refine ⟨eval% tree .lower 0, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece1 : Certified .lower (root 1 true (-1)) := by
  refine ⟨eval% tree .lower 1, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece2 : Certified .lower (root 1 true (0)) := by
  refine ⟨eval% tree .lower 2, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece3 : Certified .lower (root 3 true (-3)) := by
  refine ⟨eval% tree .lower 3, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece4 : Certified .lower (root 3 true (-1)) := by
  refine ⟨eval% tree .lower 4, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece5 : Certified .lower (root 3 true (0)) := by
  refine ⟨eval% tree .lower 5, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece6 : Certified .lower (root 3 false (-3)) := by
  refine ⟨eval% tree .lower 6, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece7 : Certified .lower (root 3 false (-1)) := by
  refine ⟨eval% tree .lower 7, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece8 : Certified .lower (root 3 false (0)) := by
  refine ⟨eval% tree .lower 8, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece9 : Certified .lower (root 4 true (-3)) := by
  refine ⟨eval% tree .lower 9, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece10 : Certified .lower (root 4 true (-1)) := by
  refine ⟨eval% tree .lower 10, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece11 : Certified .lower (root 4 true (0)) := by
  refine ⟨eval% tree .lower 11, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece12 : Certified .lower (root 4 false (-3)) := by
  refine ⟨eval% tree .lower 12, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece13 : Certified .lower (root 4 false (-1)) := by
  refine ⟨eval% tree .lower 13, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece14 : Certified .lower (root 4 false (0)) := by
  refine ⟨eval% tree .lower 14, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece15 : Certified .lower (root 5 true (-3)) := by
  refine ⟨eval% tree .lower 15, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece16 : Certified .lower (root 5 true (-1)) := by
  refine ⟨eval% tree .lower 16, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece17 : Certified .lower (root 5 true (0)) := by
  refine ⟨eval% tree .lower 17, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece18 : Certified .lower (root 5 false (-3)) := by
  refine ⟨eval% tree .lower 18, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece19 : Certified .lower (root 5 false (-1)) := by
  refine ⟨eval% tree .lower 19, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece20 : Certified .lower (root 5 false (0)) := by
  refine ⟨eval% tree .lower 20, ?_⟩
  rw [← table_eq]
  decide +kernel

public theorem lower_checked : Complete .lower := by
  simp only [Complete,plans,plans1,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨piece0, piece1, piece2, piece3, piece4,
    piece5, piece6, piece7, piece8, piece9,
    piece10, piece11, piece12, piece13, piece14,
    piece15, piece16, piece17, piece18, piece19,
    piece20⟩

end SmallerNopert.RID
