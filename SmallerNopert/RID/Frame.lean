module
public import SmallerNopert.RID.Center

@[expose] public section
namespace SmallerNopert.RID
open Cayley Matrix Noperthedron
open scoped Matrix
noncomputable section

theorem sqrt_bounds : 2.236 ≤ Real.sqrt 5 ∧ Real.sqrt 5 ≤ 2.237 := by
  constructor <;> nlinarith [five,Real.sqrt_nonneg 5]

theorem expand (m : Chart) (x y z : ℝ) :
    x^2+y^2+z^2 ≤ dir m x y z ⬝ᵥ dir m x y z := by
  have he : dir m x y z ⬝ᵥ dir m x y z = x^2+y^2+z^2 +
      match m with
      | .diagonal => (5-2*Real.sqrt 5)*x^2 + (3-Real.sqrt 5)/2*y^2 + (1-2*Real.sqrt 5/5)*z^2
      | .upper => (y^2+z^2)/4
      | .lower => (9-4*Real.sqrt 5)*(y^2+z^2) := by
    cases m <;> norm_num [dir,ev,applyVec,J,K,N,Y,golden,map_ofNat,dotProduct,Fin.sum_univ_three] <;>
      ring_nf <;> simp only [five] <;> ring
  rw [he]
  apply le_add_of_nonneg_right
  have h := sqrt_bounds.2
  have a : 0 ≤ 5-2*Real.sqrt 5 := by linarith
  have b : 0 ≤ 3-Real.sqrt 5 := by linarith
  have c : 0 ≤ 1-2*Real.sqrt 5/5 := by linarith
  have d : 0 ≤ 9-4*Real.sqrt 5 := by linarith
  cases m <;> dsimp <;> positivity

theorem frame (m : Chart) (d : V) : ∃ x y z, d = dir m x y z := by
  let r := Real.sqrt 5
  cases m
  · refine ⟨(-(3+r)*d 0-(1+r)*d 1+2*d 2)/8,(-2*r*d 0+(5+r)*d 1)/10,
      (2*d 0+(r-1)*d 1+(5+r)*d 2)/8,?_⟩
    funext i
    fin_cases i <;> norm_num [dir,ev,applyVec,J,K,N,Y,golden,map_ofNat,r] <;>
      ring_nf <;> simp only [five] <;> ring
  · refine ⟨d 0,(d 1-(r-2)*d 2)/(1+(r-2)^2),(d 2+(r-2)*d 1)/(1+(r-2)^2),?_⟩
    funext i
    fin_cases i <;> norm_num [dir,ev,applyVec,J,K,N,golden,map_ofNat,r] <;> field_simp <;> ring
  · refine ⟨d 0,(4*d 1-2*d 2)/5,(4*d 2+2*d 1)/5,?_⟩
    funext i
    fin_cases i <;> norm_num [dir,ev,applyVec,J,K,N,map_ofNat] <;> ring

theorem components (m : Chart) (d : V) (hd : d ⬝ᵥ d ≤ (cap m)^2) :
    ∃ x y z, d = dir m x y z ∧ |x| ≤ cap m ∧ |y| ≤ cap m ∧ |z| ≤ cap m := by
  obtain ⟨x,y,z,rfl⟩ := frame m d
  have h := (expand m x y z).trans hd
  have hp : 0 ≤ cap m := by unfold cap; split <;> norm_num
  refine ⟨x,y,z,rfl,?_,?_,?_⟩ <;> apply le_of_sq_le_sq _ hp <;> rw [sq_abs] <;> nlinarith

def slopeV (a b : ℝ) : V := ![a,b,1]

theorem ray_look {R : Sep.Mat} {a b : ℝ} {n : V} (look : Looks R (slopeV a b))
    (eq : n = (20:ℝ) • slopeV a b) : Looks R n := by
  obtain ⟨c,hc⟩ := look
  exact ⟨c/20,by rw [eq,smul_smul,div_mul_cancel₀ _ (by norm_num),hc]⟩

end
end SmallerNopert.RID
end
