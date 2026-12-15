module
public import SmallerNopert.RID.Sound
public import SmallerNopert.RID.Decode
public meta import SmallerNopert.RID.Decode
namespace SmallerNopert.RID

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def table : List (Test I) := eval% tests .diagonal
private theorem table_eq : table = tests .diagonal := by rfl

private theorem piece0 : Certified .diagonal (root 3 true (-3)) := by
  refine ⟨eval% tree .diagonal 0, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece1 : Certified .diagonal (root 3 true (-2)) := by
  refine ⟨eval% tree .diagonal 1, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece2 : Certified .diagonal (root 3 true (1)) := by
  refine ⟨eval% tree .diagonal 2, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece3 : Certified .diagonal (root 3 true (2)) := by
  refine ⟨eval% tree .diagonal 3, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece4 : Certified .diagonal (root 3 false (-3)) := by
  refine ⟨eval% tree .diagonal 4, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece5 : Certified .diagonal (root 3 false (-2)) := by
  refine ⟨eval% tree .diagonal 5, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece6 : Certified .diagonal (root 3 false (1)) := by
  refine ⟨eval% tree .diagonal 6, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece7 : Certified .diagonal (root 3 false (2)) := by
  refine ⟨eval% tree .diagonal 7, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece8 : Certified .diagonal (root 4 true (-3)) := by
  refine ⟨eval% tree .diagonal 8, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece9 : Certified .diagonal (root 4 true (-2)) := by
  refine ⟨eval% tree .diagonal 9, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece10 : Certified .diagonal (root 4 true (1)) := by
  refine ⟨eval% tree .diagonal 10, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece11 : Certified .diagonal (root 4 true (2)) := by
  refine ⟨eval% tree .diagonal 11, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece12 : Certified .diagonal (root 4 false (-3)) := by
  refine ⟨eval% tree .diagonal 12, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece13 : Certified .diagonal (root 4 false (-2)) := by
  refine ⟨eval% tree .diagonal 13, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece14 : Certified .diagonal (root 4 false (1)) := by
  refine ⟨eval% tree .diagonal 14, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece15 : Certified .diagonal (root 4 false (2)) := by
  refine ⟨eval% tree .diagonal 15, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece16 : Certified .diagonal (root 5 true (-3)) := by
  refine ⟨eval% tree .diagonal 16, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece17 : Certified .diagonal (root 5 true (-2)) := by
  refine ⟨eval% tree .diagonal 17, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece18 : Certified .diagonal (root 5 true (1)) := by
  refine ⟨eval% tree .diagonal 18, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece19 : Certified .diagonal (root 5 true (2)) := by
  refine ⟨eval% tree .diagonal 19, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece20 : Certified .diagonal (root 5 false (-3)) := by
  refine ⟨eval% tree .diagonal 20, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece21 : Certified .diagonal (root 5 false (-2)) := by
  refine ⟨eval% tree .diagonal 21, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece22 : Certified .diagonal (root 5 false (1)) := by
  refine ⟨eval% tree .diagonal 22, ?_⟩
  rw [← table_eq]
  decide +kernel

private theorem piece23 : Certified .diagonal (root 5 false (2)) := by
  refine ⟨eval% tree .diagonal 23, ?_⟩
  rw [← table_eq]
  decide +kernel

public theorem diagonal_checked : Complete .diagonal := by
  simp only [Complete,plans,plans0,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨piece0, piece1, piece2, piece3, piece4,
    piece5, piece6, piece7, piece8, piece9,
    piece10, piece11, piece12, piece13, piece14,
    piece15, piece16, piece17, piece18, piece19,
    piece20, piece21, piece22, piece23⟩

end SmallerNopert.RID
