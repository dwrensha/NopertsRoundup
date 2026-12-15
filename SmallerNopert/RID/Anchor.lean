module
public import SmallerNopert.RID.Switch

@[expose] public section
namespace SmallerNopert.RID
open Cayley Matrix Noperthedron
open scoped Matrix
noncomputable section

def pole : V := ![0,(1:ℝ)/2,1]

def q0 : V := ![0,(5-3*Real.sqrt 5)/10,(5-Real.sqrt 5)/10]

theorem five : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem five3 : Real.sqrt 5 ^ 3 = 5*Real.sqrt 5 := by rw [pow_succ,five]

theorem golden (a b : ℤ) :
    Golden.valHom ⟨a,b⟩ = (a:ℝ) + b * Real.sqrt 5 := rfl

theorem entry (M : Matrix (Fin 3) (Fin 3) Golden) (i j : Fin 3) :
    evalM M i j = Golden.valHom (M i j) := rfl

set_option maxHeartbeats 800000 in
theorem anchor_eq : cayV q0 = base .upper := by
  rw [← Q_one]
  have dn : 1^2 + q0 ⬝ᵥ q0 ≠ 0 := by linarith [dot_pos q0]
  unfold Q
  rw [inv_smul_eq_iff₀ dn]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [num,base,entry,map_ofNat,anchor,q0,golden,dotProduct,Fin.sum_univ_three] <;>
    ring_nf <;> simp only [five,five3] <;> ring

theorem anchor_neg : cayV (-q0) = base .upper * rot 18 := by
  have e : cayV (-q0) = (cayV q0)ᵀ := by
    rw [← Q_one,← Q_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q,num] <;> ring_nf <;> simp
  have h : anchor .upper * gZ 18 = (4:Golden) • (anchor .upper)ᵀ := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  rw [e,anchor_eq,base,rot,Matrix.smul_mul,Matrix.mul_smul,← map_mul,h,evalM_smul,
    evalM_transpose,Matrix.transpose_smul,map_ofNat,smul_smul,smul_smul]
  norm_num

theorem anchor_sym : base .upper * rot 24 = Q 0 pole * base .upper := by
  let H : Matrix (Fin 3) (Fin 3) Golden := !![-5,0,0;0,-3,4;0,4,3]
  have h : (5:Golden) • (anchor .upper * gZ 24) = (4:Golden) • (H * anchor .upper) := by
    unfold H
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hh : Q 0 pole = (1/5:ℝ) • evalM H := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q,num,pole,H,entry,map_ofNat,dotProduct,Fin.sum_univ_three]
  have he := congrArg evalM h
  rw [evalM_smul,evalM_smul,map_mul,map_mul,map_ofNat,map_ofNat] at he
  rw [base,rot,hh,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul]
  convert congrArg (fun M : Sep.Mat => (1/400:ℝ) • M) he using 1 <;>
    simp only [smul_smul] <;> norm_num

theorem anchor_far : 1/16 ≤ q0 ⬝ᵥ q0 := by
  norm_num [q0,dotProduct,Fin.sum_univ_three]
  nlinarith [five,Real.sqrt_nonneg 5]

end
end SmallerNopert.RID
end
