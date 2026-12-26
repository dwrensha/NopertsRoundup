module
public import Nopert.Chiral.Support
public import SnubCube.Boxes

@[expose] public section
namespace IcoChiral
open SnubCube.FD

variable {b : Box} {X : ℕ → ℝ}

theorem unit_split (hu : UnitBox b) (hx : b.InBox X) (i : ℕ) :
    UnitBox (b.split i).1 ∧ UnitBox (b.split i).2 := by
  let m := (b.l i+b.h i)/2
  constructor
  · intro j hj
    refine ⟨(hu j hj).1,?_⟩
    change (((b.hi.set i m).getD j 0 : ℚ):ℝ) ≤ 1
    rcases getD_set_cases b.hi i j m with e|⟨rfl,e⟩
    · rw [e]; exact (hu j hj).2
    · rw [e]
      unfold m
      push_cast
      linarith [(hx j hj).1,(hx j hj).2,(hu j hj).2]
  · intro j hj
    refine ⟨?_,(hu j hj).2⟩
    change -1 ≤ (((b.lo.set i m).getD j 0 : ℚ):ℝ)
    rcases getD_set_cases b.lo i j m with e|⟨rfl,e⟩
    · rw [e]; exact (hu j hj).1
    · rw [e]
      unfold m
      push_cast
      linarith [(hx j hj).1,(hx j hj).2,(hu j hj).1]

end IcoChiral
