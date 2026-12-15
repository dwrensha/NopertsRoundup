module
public import SmallerNopert.Separation.Rotation
public import SmallerNopert.Support
public import SmallerNopert.Endpoint
public import SmallerNopert.Moves

@[expose] public section
namespace SmallerNopert.Sep
open Cayley Matrix Noperthedron
open scoped Matrix
noncomputable section

abbrev V := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def vec (S : Triple ℝ) : V := ![S.1,S.2.1,S.2.2]
def normal (U a b d h : ℝ) : V := ![U*a,U*b,h*d]
def radiusVec (U x y z r h : ℝ) : V :=
  ![h*r*x/U^3, h*r*y/U^3, h^2*r*z/U^4]

theorem eval_score (U a b d h : ℝ) (S : Triple ℝ) :
    normal U a b d h ⬝ᵥ vec S = score U a b d h S := by
  simp [normal, vec, score, dotProduct, Fin.sum_univ_three]; ring

/-- After clearing the Cayley denominator the gap consists of a static
support deficit and the gain from rotation. Both have a common factor h. -/
theorem gain_identity (U a b d x y z r h : ℝ) (S T : Triple ℝ) (hU : 0 < U) :
    let v := radiusVec U x y z r h
    let w := normal U a b d h
    let D := cayleyDenom (v 0) (v 1) (v 2)
    U^8 * (w ⬝ᵥ (cayleyNumeratorMatrix (v 0) (v 1) (v 2) *ᵥ vec S) -
      D*(w ⬝ᵥ vec T) + (score U a b d h T - score U a b d h S)) =
      h * gain U a b d h (amount U a b d h S T) r h x y z h S := by
  simp [radiusVec,normal,vec,cayleyDenom,cayleyNumeratorMatrix,
    mulVec, dotProduct, Fin.sum_univ_three, gain, amount, score, linear, quad]
  field_simp
  ring

variable {c : Cell} {u v x y z r h : ℝ}

theorem endpoint_gain (hp : Positive c) (hc : Inside c u v x y z r h)
    {a b d : ℤ} {S T : Triple ℤ}
    (hst : (c.h.lo = c.U ∧ c.h.hi = c.U) ∨ a*S.1+b*S.2.1 = a*T.1+b*T.2.1)
    (ok : ∀ m, c.h.End m → rotation c a b d S T m = true) :
    let w := normal c.U a b d h
    let R := cayV (radiusVec c.U x y z r h)
    w ⬝ᵥ vec (lift3 T) ≤ w ⬝ᵥ (R *ᵥ vec (lift3 S)) := by
  intro w R
  let U : ℝ := c.U
  let P := lift3 S
  let Q := lift3 T
  let F := fun m => gain U a b d m (amount U a b d m P Q) r h x y z h P
  obtain ⟨m,hm,hle⟩ := affine hc.hh F (by intros; simp only [F,gain,amount,quad,score]; ring)
  have bound := (rotation_bound hp hc (ok m hm)).trans hle
  have hs : score U (a:ℝ) b d h Q - score U a b d h P = h * cost a b d P Q := by
    rcases hst with hst|hst
    · have he : h = U := le_antisymm (by simpa [U,hst.2] using hc.hh.2)
        (by simpa [U,hst.1] using hc.hh.1)
      rw [he]; simp only [cost,score]; ring
    · have e : (a:ℝ)*P.1+b*P.2.1 = a*Q.1+b*Q.2.1 := by
        simp only [P,Q,lift3]; exact_mod_cast hst
      simp only [score,cost,e]; ring
  let t := radiusVec U x y z r h
  let D := cayleyDenom (t 0) (t 1) (t 2)
  have hD : 0 < D := cayleyDenom_pos _ _ _
  have id := gain_identity U a b d x y z r h P Q hp.U
  dsimp only at id
  rw [cayleyNumeratorMatrix_eq_denom_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, hs] at id
  change U^8 * (D*(w ⬝ᵥ (R *ᵥ vec P)) - D*(w ⬝ᵥ vec Q) + h * cost a b d P Q) = h * F h at id
  have hU : 0 < U := hp.U
  apply le_of_mul_le_mul_left _ hD
  apply le_of_mul_le_mul_left _ (pow_pos hU 8)
  have hb : h*(cost a b d P Q * U^8) ≤ h * F h :=
    mul_le_mul_of_nonneg_left bound (hp.h.trans hc.hh.1)
  change U^8 * (D * (w ⬝ᵥ vec Q)) ≤ U^8 * (D * (w ⬝ᵥ (R *ᵥ vec P)))
  linarith only [id,hb]

def fn (w : V) : ℝ³ →ₗ[ℝ] ℝ where
  toFun x := w ⬝ᵥ x.ofLp
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

def index (i : ℕ) : Fin 60 := ⟨i%60,Nat.mod_lt _ (by decide)⟩

theorem point_vec (e : Bool) (i : Fin 60) :
    vec (lift3 (Endpoint.vertex e i.val)) = (80*(Endpoint.denominator:ℝ)) •
      (Endpoint.point e i).ofLp := by
  have hd : (Endpoint.denominator:ℝ) ≠ 0 := by norm_num [Endpoint.denominator]
  funext k
  fin_cases k <;> simp [Endpoint.point,Endpoint.vertex,vec,lift3] <;> field_simp

theorem endpoint_sound (hp : Positive c) (hc : Inside c u v x y z r h)
    {s : ℕ} (hs : s < 60) {p : Normal} (ht : p.top < 60) {e : Bool}
    (ok : endpoint c s p e = true) :
    let w := normal c.U p.a p.b p.d h
    let T := index p.top
    let R := cayV (radiusVec c.U x y z r h)
    0 < fn w (Endpoint.point e T) ∧
    (∀ k : Fin 4, fn w (Endpoint.point e (Support.adjacent T k)) ≤ fn w (Endpoint.point e T)) ∧
    fn w (Endpoint.point e T) ≤ fn w (R.toEuclideanLin (Endpoint.point e (index s))) := by
  intro w T R
  simp only [endpoint,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,ends_iff,
    List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  let A : ℝ := 80*Endpoint.denominator
  have hA : 0 < A := by norm_num [A, Endpoint.denominator]
  let P (i : ℕ) := lift3 (Endpoint.vertex e i)
  let f (i : ℕ) (m : ℝ) := score (c.U:ℝ) p.a p.b p.d m (P i)
  have top : T.val = p.top := Nat.mod_eq_of_lt ht
  have sc (i : Fin 60) : f i.val h = A * fn w (Endpoint.point e i) := by
    unfold f P
    rw [← eval_score,point_vec,dotProduct_smul]
    rfl
  refine ⟨?_,?_,?_⟩
  · obtain ⟨m,hm,le⟩ := affine hc.hh (f p.top) (by intros; simp only [f,score]; ring)
    have hpos : 0 < f p.top m := by
      simp only [f,P,lift3,score]
      have hm0 := (ok.2 m hm).1.1
      unfold score at hm0
      exact_mod_cast hm0
    apply pos_of_mul_pos_right _ hA.le
    rw [← sc,top]
    exact hpos.trans_le le
  · intro k
    let j := Support.adjacent T k
    obtain ⟨m,hm,le⟩ := affine hc.hh (fun t => f p.top t - f j.val t)
      (by intros; simp only [f,score]; ring)
    have he : j.val = Support.neighbor p.top k.val := by
      change Support.neighbor T.val _ = _
      rw [top]
    have hle : f j.val m ≤ f p.top m := by
      simp only [he,f,P,lift3,score]
      have hmk := (ok.2 m hm).1.2 k.val k.isLt
      unfold score at hmk
      exact_mod_cast hmk
    apply le_of_mul_le_mul_left _ hA
    rw [← sc, ← sc,top]
    exact sub_nonneg.mp ((sub_nonneg.mpr hle).trans le)
  · have gain := endpoint_gain hp hc ok.1 (fun m hm => (ok.2 m hm).2)
    dsimp only at gain
    have hs' : (index s).val = s := Nat.mod_eq_of_lt hs
    rw [← top, ← hs', point_vec, point_vec, mulVec_smul, dotProduct_smul, dotProduct_smul] at gain
    exact le_of_mul_le_mul_left gain hA

end
end SmallerNopert.Sep
end
