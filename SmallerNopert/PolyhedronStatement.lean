module

public import SmallerNopert.Geometry
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

@[expose] public section

namespace SmallerNopert
open scoped Matrix

def sampleIndex (i : Fin 3) : Fin 60 := ⟨i.val, by omega⟩

theorem sample_determinant :
    (Matrix.of fun i j : Fin 3 => vZ (sampleIndex i) j).det = (⟨4096000,2048000⟩ : Golden) := by
  decide +kernel

theorem sample_independent : LinearIndependent ℝ (fun i : Fin 3 => vertex (sampleIndex i)) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => vertex (sampleIndex i) j
  let Z : Matrix (Fin 3) (Fin 3) Golden := fun i j => vZ (sampleIndex i) j
  have hval : M.det = Golden.valHom Z.det / 80^3 := by
    rw [Matrix.det_fin_three,Matrix.det_fin_three]
    simp only [M,Z,vertex,map_add,map_sub,map_mul]
    ring
  have hdet : M.det ≠ 0 := by
    rw [hval,show Z.det = (⟨4096000,2048000⟩ : Golden) from sample_determinant]
    apply ne_of_gt
    norm_num [Golden.valHom,Zsqrtd.toReal_apply]
    positivity
  exact LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
    (Matrix.linearIndependent_rows_of_det_ne_zero hdet)

theorem hull_interior_nonempty : (interior hull).Nonempty := by
  have hmem (j : Fin 60) : vertex j ∈ Set.range vertex := ⟨j,rfl⟩
  have hvs (j : Fin 60) : vertex j ∈ vectorSpan ℝ (Set.range vertex) := by
    have h := vsub_mem_vectorSpan ℝ (hmem j) (hmem (negativeIndex j))
    rw [vertex_antipode,vsub_eq_sub,sub_neg_eq_add] at h
    have h' := Submodule.smul_mem _ (1/2 : ℝ) h
    rwa [smul_add,← add_smul,show (1/2 : ℝ)+1/2 = 1 by norm_num,one_smul] at h'
  have hspan : Submodule.span ℝ (Set.range fun i : Fin 3 => vertex (sampleIndex i)) = ⊤ :=
    sample_independent.span_eq_top_of_card_eq_finrank (by simp)
  have htop : vectorSpan ℝ (Set.range vertex) = ⊤ := by
    rw [eq_top_iff,← hspan,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact hvs _
  unfold hull
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ ⟨_,hmem 0⟩]
  exact htop

/-- Convert non-Rupertness of the candidate to the repository's public statement. -/
theorem exists_nonRupert_of_hull (h : ¬ IsRupert vertices) : ExistsNonRupertPolyhedron := by
  refine ⟨vertices, ?_, h⟩
  simpa [vertices_coe, hull] using hull_interior_nonempty

end SmallerNopert
end
