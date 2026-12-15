module
public import SmallerNopert.RID.Regions

@[expose] public section
namespace SmallerNopert.RID
open Cayley Matrix Noperthedron
open scoped Matrix
noncomputable section

open Cayley.K

theorem view_slopes (u v : ℝ) (hd : 0 < 1-(u*u+v*v))
    (hc : InChamber (outerRot u v 2)) :
    let d := 1-(u*u+v*v)
    Looks (outerRot u v) (slopeV (2*u/d) (2*v/d)) ∧
      phi^2*(2*u/d) + phi*(2*v/d) ≤ 1 := by
  obtain ⟨a,b,c⟩ := outerRot_row2 u v
  let t := (1-(u*u+v*v))/(1+u^2+v^2)
  have ht : 0 < t := div_pos hd (by positivity)
  have he : outerRot u v 2 = t • slopeV (2*u/(1-(u*u+v*v))) (2*v/(1-(u*u+v*v))) := by
    funext i
    have cancel (x : ℝ) : t*(x/(1-(u*u+v*v))) = x/(1+u^2+v^2) := by
      unfold t
      rw [div_mul_div_comm,mul_comm _ x,mul_div_mul_right _ _ hd.ne']
    fin_cases i <;> simp [a,b,c,slopeV,cancel]
    unfold t
    ring
  refine ⟨⟨t,he⟩,?_⟩
  have h := hc.2.2
  rw [he] at h
  simp [slopeV] at h
  apply le_of_mul_le_mul_left _ ht
  linarith only [h]

theorem patch_sound (diag : Complete .diagonal) (lo : Complete .lower) (hi : Complete .upper)
    (b : KBox) (p : Fin 5 → ℝ) (hp : p ∈ b.pts) (ok : patch b = true) :
    GlobalExcluded b.face p := by
  intro _ _ hr hx hy hc _
  simp only [patch,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨sc,pos⟩,ok⟩ := ok
  have u := inside hp sc 0
  have v := inside hp sc 1
  have hd := (point 1).add (u.sq.add v.sq).neg
  rw [Int.cast_one,← sub_eq_add_neg] at hd
  have hpos := hd.pos pos
  have hs := outerRot_mem_SO3 (p 0) (p 1)
  obtain ⟨look,ch⟩ := view_slopes _ _ hpos hc
  rcases ok with ⟨⟨⟨hf,bd⟩,a⟩,c⟩|⟨hf,w⟩
  · apply diagonal diag hs look ch (slope_bound u hd hpos a) (slope_bound v hd hpos c)
    have r : p 4 ≤ 1/32 := by
      have h : 32*((rangeI b 4).hi:ℝ) ≤ unit := by exact_mod_cast bd
      apply le_of_mul_le_mul_right _ posUnit
      exact (inside hp sc 4).2.trans (by linarith! only [h])
    have x := abs_le.mp hx
    have y := abs_le.mp hy
    have g : 1+(p 2)^2+(p 3)^2 ≤ 3 := by nlinarith
    have e : (p 4)^2 ≤ (1/32:ℝ)^2 := by nlinarith
    norm_num [hf,rOf,faceR,dotProduct,Fin.sum_univ_three]
    nlinarith only [e,mul_le_mul_of_nonneg_left g (sq_nonneg (p 4))]
  · have dist := err_has hp sc hf
    rcases w with ⟨⟨a,c⟩,e⟩|⟨⟨a,c⟩,e⟩
    · refine lower lo hs look ?_ (slope_bound v hd hpos c) (f := b.face) ?_
      · simpa using slope_bound u hd hpos a
      · exact (dist_bound (by norm_num : (0:ℤ) < 576) dist e).trans (by norm_num)
    · refine upper hi hs look ?_ (slope_bound v hd hpos c) (f := b.face) ?_
      · simpa using slope_bound u hd hpos a
      · exact (dist_bound (by norm_num : (0:ℤ) < 256) dist e).trans (by norm_num)

end
end SmallerNopert.RID
end
