module

public import SmallerNopert.GeometryData
public import Noperthedron.PointSym
public import Noperthedron.Rupert.Basic

@[expose] public section

namespace SmallerNopert
open scoped Matrix

noncomputable def evalM : Matrix (Fin 3) (Fin 3) Golden →+*
    Matrix (Fin 3) (Fin 3) ℝ := Golden.valHom.mapMatrix

theorem evalM_smul (c : Golden) (A : Matrix (Fin 3) (Fin 3) Golden) :
    evalM (c • A) = Golden.valHom c • evalM A := by
  ext i j
  exact Golden.valHom.map_mul c (A i j)

theorem evalM_transpose (A : Matrix (Fin 3) (Fin 3) Golden) :
    evalM Aᵀ = (evalM A)ᵀ := rfl

noncomputable def rot (i : Fin 60) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 4 : ℝ) • evalM (gZ i)

noncomputable def vertex (i : Fin 60) : ℝ³ :=
  WithLp.toLp 2 (fun k => Golden.valHom (vZ i k) / 80)

noncomputable def hull : Set ℝ³ := convexHull ℝ (Set.range vertex)

noncomputable def vertices : Finset ℝ³ := Finset.univ.image vertex

theorem vertices_coe : (vertices : Set ℝ³) = Set.range vertex := by
  ext p
  simp [vertices]

theorem rot_identity : rot identityIndex = 1 := by
  simp [rot, group_identity, evalM_smul, smul_smul, Golden.valHom, Zsqrtd.toReal_apply]

theorem rot_inverse (i : Fin 60) : rot (inverseIndex i) = (rot i)ᵀ := by
  simp [rot, group_transpose, evalM_transpose, Matrix.transpose_smul]

theorem rot_generator_product (i : Fin 2) (j : Fin 60) :
    rot (generatorIndex i) * rot j = rot (stepProduct i j) := by
  simp only [rot, Matrix.smul_mul, Matrix.mul_smul, ← map_mul, generator_product,
    evalM_smul, map_ofNat, smul_smul]
  norm_num [Golden.valHom, Zsqrtd.toReal_apply]

theorem rot_word_product (w : List (Fin 2)) (j : Fin 60) :
    rot (wordStep w identityIndex) * rot j = rot (wordStep w j) := by
  induction w with
  | nil => simp [wordStep, rot_identity]
  | cons a w ih =>
    simp only [wordStep]
    rw [← rot_generator_product, Matrix.mul_assoc, ih, rot_generator_product]

theorem rot_product (i j : Fin 60) : rot i * rot j = rot (productIndex i j) := by
  simpa only [word_complete, productIndex] using rot_word_product (word i) j

theorem rot_orthogonal (i : Fin 60) : rot i * (rot i)ᵀ = 1 := by
  simp only [rot, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    ← evalM_transpose, ← map_mul, group_orthogonal, evalM_smul, map_ofNat,
    map_one, smul_smul]
  norm_num

theorem rot_mem_SO3 (i : Fin 60) : rot i ∈ SO3 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨rot_orthogonal i, ?_⟩
  simp only [rot, Matrix.det_smul, Fintype.card_fin]
  change (1 / 4 : ℝ) ^ 3 * (Golden.valHom.mapMatrix (gZ i)).det = 1
  rw [← RingHom.map_det, group_determinant]
  norm_num [Golden.valHom, Zsqrtd.toReal_apply]

theorem rot_generator_vertex (i : Fin 2) (j : Fin 60) :
    (rot (generatorIndex i)).toEuclideanLin (vertex j) = vertex (stepAction i j) := by
  have h : evalM (gZ (generatorIndex i)) *ᵥ (Golden.valHom ∘ vZ j) =
      (4 : ℝ) • (Golden.valHom ∘ vZ (stepAction i j)) := by
    ext k
    change ((gZ (generatorIndex i)).map Golden.valHom *ᵥ (Golden.valHom ∘ vZ j)) k = _
    rw [← Golden.valHom.map_mulVec]
    rw [generator_action]
    simp [Pi.smul_apply, smul_eq_mul, Golden.valHom, Zsqrtd.toReal_apply]
    ring
  ext k
  simp only [vertex, rot, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  have h' := congrFun h k
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, evalM,
    RingHom.mapMatrix_apply, Matrix.map_apply, Function.comp_apply,
    Pi.smul_apply, smul_eq_mul] at h' ⊢
  linarith

theorem rot_word_vertex (w : List (Fin 2)) (j : Fin 60) :
    (rot (wordStep w identityIndex)).toEuclideanLin (vertex j) = vertex (wordImage w j) := by
  induction w with
  | nil => simp [wordStep, wordImage, rot_identity]
  | cons a w ih =>
    simp only [wordStep, wordImage]
    rw [← rot_generator_product]
    have he (A B : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ³) :
        (A * B).toEuclideanLin p = A.toEuclideanLin (B.toEuclideanLin p) := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [he, ih, rot_generator_vertex]

theorem rot_vertex (i j : Fin 60) :
    (rot i).toEuclideanLin (vertex j) = vertex (actionIndex i j) := by
  simpa only [word_complete, actionIndex] using rot_word_vertex (word i) j

theorem vertex_antipode (i : Fin 60) : vertex (negativeIndex i) = -vertex i := by
  ext k
  simp [vertex, vertex_negative, Pi.neg_apply, map_neg, neg_div]

theorem hull_pointSym : PointSym hull := by
  apply hull_preserves_pointsym
  rintro _ ⟨i, rfl⟩
  exact ⟨negativeIndex i, vertex_antipode i⟩

theorem rot_hull (i : Fin 60) : (rot i).toEuclideanLin '' hull = hull := by
  have hsub (j : Fin 60) : (rot j).toEuclideanLin '' Set.range vertex ⊆ Set.range vertex := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨actionIndex j k, (rot_vertex j k).symm⟩
  have himage : (rot i).toEuclideanLin '' Set.range vertex = Set.range vertex := by
    apply Set.Subset.antisymm (hsub i)
    intro p hp
    refine ⟨(rot (inverseIndex i)).toEuclideanLin p, hsub _ ⟨p, hp, rfl⟩, ?_⟩
    rw [rot_inverse]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      rot_orthogonal, Matrix.one_mulVec, WithLp.toLp_ofLp]
  rw [hull, LinearMap.image_convexHull, himage]

end SmallerNopert

end
