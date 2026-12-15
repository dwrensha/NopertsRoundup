module
public import SmallerNopert.RID.Anchor
public import SmallerNopert.Separation.Sound

@[expose] public section
namespace SmallerNopert.RID
open Cayley Matrix Noperthedron
open scoped Matrix
noncomputable section

open Cayley.K

variable {b : KBox} {p : Fin 5 → ℝ}

theorem inside (hp : p ∈ b.pts) (h : p2 b.K * scale b = unit) (i : Fin 5) :
    (rangeI b i).Has (p i) := by
  obtain ⟨l,u⟩ := Sep.coord hp i
  have pos : 0 ≤ (scale b : ℝ) := by unfold scale; positivity
  unfold I.Has rangeI
  dsimp
  rw [← h,Int.cast_mul,Int.cast_mul,Int.cast_mul]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right l pos,mul_le_mul_of_nonneg_right u pos]

theorem slope_bound {u d : I} {x y : ℝ} {l h : ℤ} (hu : u.Has x) (hd : d.Has y)
    (hy : 0 < y) (ok : slopes u d l h = true) :
    l/1000 ≤ 2*x/y ∧ 2*x/y ≤ h/1000 := by
  simp only [slopes,decide_eq_true_eq] at ok
  have le := ((point 2000 |>.mul hu).add ((point l).mul hd).neg).nonneg ok.1
  have ge := ((point h |>.mul hd).add ((point 2000).mul hu).neg).nonneg ok.2
  rw [le_div_iff₀ hy,div_le_iff₀ hy]
  norm_num at le ge
  constructor <;> linarith

theorem err_has (hp : p ∈ b.pts) (h : p2 b.K * scale b = unit)
    (hf : b.face = 4 ∨ b.face = 5) :
    let d := rOf true b.face p - signed b.face q0
    (err b).Has (100 * (d ⬝ᵥ d)) := by
  have g : I.Has ⟨629397181890196,629397181890197⟩ (Real.sqrt 5) := by
    have z := enclose_has ⟨0,1⟩
    rw [golden] at z
    norm_num at z
    exact z
  have sg {a : I} {x : ℝ} (hx : a.Has x) : (signed b.face a).Has (signed b.face x) := by
    unfold signed; split
    · exact hx
    · exact hx.neg
  have r := inside hp h 4
  have x := (point 10).mul (r.mul (inside hp h 2))
  have y := ((point 10).mul (r.mul (inside hp h 3))).add (sg ((point 5).add ((point 3).mul g).neg)).neg
  have z := ((point 10).mul (sg r)).add (sg ((point 5).add g.neg)).neg
  dsimp only
  convert (x.sq.add y.sq).add z.sq using 1
  · rfl
  rcases hf with e|e <;>
    norm_num [e,rOf,faceR,signed,q0,dotProduct,Fin.sum_univ_three] <;> ring

theorem dist_bound {n : ℤ} (hn : 0 < n) {d : V} {a : I} (hd : a.Has (100 * (d ⬝ᵥ d)))
    (ok : n * a.hi ≤ 100*unit) : d ⬝ᵥ d ≤ 1/(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : (n:ℝ) * a.hi ≤ 100*(unit:ℝ) := by exact_mod_cast ok
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ posUnit
  linarith only [h,mul_le_mul_of_nonneg_left hd.2 hp.le]

end
end SmallerNopert.RID
end
