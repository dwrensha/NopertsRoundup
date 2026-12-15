module
public import SnubCube.Cover

/-! Combining the three kinds of leaves. Splitting and the chart
construction are adapted from NopertTriakisTetrahedron, FD/TreeSound. -/
@[expose] public section
namespace SnubCube.FD
noncomputable section
set_option maxHeartbeats 1500000

private theorem small_mul (a b c d x y : ℝ) (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (hc : 0 ≤ c) (hl : -1/128 ≤ a*d) (hu : b*d ≤ 1/128) : |y*x| ≤ 1/128 := by
  have h0 := hc.trans hy.1
  rw [abs_le]
  rcases le_total 0 x with h|h
  · exact ⟨le_trans (by norm_num) (mul_nonneg h0 h),
      (mul_le_mul hy.2 hx.2 h (h0.trans hy.2)).trans (by linarith)⟩
  · constructor
    · nlinarith only [hl, mul_le_mul_of_nonneg_left hx.1 (h0.trans hy.2),
        mul_le_mul_of_nonpos_right hy.2 h]
    · exact (mul_nonpos_of_nonneg_of_nonpos h0 h).trans (by norm_num)

def Good (b : Box) (x : ℕ → ℝ) :=
  x 1 ≤ x 0 → ¬ Passage (x 0) (x 1) (b.rR x 0) (b.rR x 1) (b.rR x 2)

theorem hole_sound {b : Box} {x : ℕ → ℝ} (h : holeOK b = true) (hx : b.InBox x) :
    Good b x := by
  simp only [holeOK,decide_eq_true_eq] at h
  obtain ⟨hf,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  have hl : (9:ℝ)/32 + b.h 4 ≤ b.l 0 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h0
  have hu : (b.h 0:ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h1
  have hq : (0:ℝ) ≤ b.l 1 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h2
  have hq' : (b.h 1:ℝ) ≤ 1/64 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h3
  have hz : (0:ℝ) ≤ b.l 4 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h4
  have hz' : (b.h 4:ℝ) ≤ 3/16 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h5
  intro _
  simp [Box.rR,Box.cR,Box.faceSgn,hf]
  apply Contact.cap_sound
  have hρ := hx 4 (by decide)
  have hp := hx 0 (by decide)
  have hQ := hx 1 (by decide)
  exact ⟨by linarith [hρ.2,hp.1],hp.2.trans hu,⟨hq.trans hQ.1,hQ.2.trans hq'⟩,
    small_mul _ _ _ _ _ _ (hx 2 (by decide)) hρ hz (by simpa using (Rat.cast_le (K:=ℝ)).mpr h6) (by simpa using (Rat.cast_le (K:=ℝ)).mpr h7),
    small_mul _ _ _ _ _ _ (hx 3 (by decide)) hρ hz (by simpa using (Rat.cast_le (K:=ℝ)).mpr h8) (by simpa using (Rat.cast_le (K:=ℝ)).mpr h9),
    ⟨hz.trans hρ.1,hρ.2.trans hz'⟩⟩

theorem getD_set_cases (l : List ℚ) (i j : ℕ) (m : ℚ) :
    (l.set i m).getD j 0 = l.getD j 0 ∨ (j = i ∧ (l.set i m).getD j 0 = m) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hl : i < l.length
    · right; simp [hl]
    · left; simp [hl]
  · left; simp [h]

theorem inBox_split {b : Box} {x : ℕ → ℝ} (hx : b.InBox x) (i : ℕ) :
    (b.split i).1.InBox x ∨ (b.split i).2.InBox x := by
  set m := (b.l i + b.h i) / 2 with hm
  rcases le_total (x i) m with h | h
  · left
    intro j hj
    obtain ⟨h1, h2⟩ := hx j hj
    refine ⟨h1, ?_⟩
    show x j ≤ ((b.hi.set i m).getD j 0 : ℚ)
    rcases getD_set_cases b.hi i j m with e | ⟨rfl, e⟩
    · rw [e]; exact h2
    · rw [e]; exact h
  · right
    intro j hj
    obtain ⟨h1, h2⟩ := hx j hj
    refine ⟨?_, h2⟩
    show (((b.lo.set i m).getD j 0 : ℚ) : ℝ) ≤ x j
    rcases getD_set_cases b.lo i j m with e | ⟨rfl, e⟩
    · rw [e]; exact h1
    · rw [e]; exact h

theorem Tree.check_sound {t : Tree} {b : Box} {x : ℕ → ℝ}
    (h : t.check b = true) (hx : b.InBox x) : Good b x := by
  induction t generalizing b with
  | split i l r ihl ihr =>
    simp only [Tree.check,Bool.and_eq_true] at h
    rcases inBox_split hx i with hl|hr
    · exact ihl (b := (b.split i).1) h.1.2 hl
    · exact ihr (b := (b.split i).2) h.2 hr
  | hole => exact hole_sound h hx
  | cert ts => exact fun _ => cert_sound h hx
  | dom =>
    intro hq
    simp only [Tree.check,decide_eq_true_eq] at h
    have he : (b.h 0:ℝ) < b.l 1 := by exact_mod_cast h
    exact (not_lt_of_ge hq ((hx 0 (by decide)).2.trans_lt (he.trans_le (hx 1 (by decide)).1))).elim

private theorem axis {v ρ : ℝ} (h : |v| ≤ ρ) : |v/ρ| ≤ 1 ∧ ρ*(v/ρ) = v := by
  have hρ := (abs_nonneg v).trans h
  rcases hρ.eq_or_lt with e|e
  · subst ρ
    have he := abs_nonpos_iff.mp h
    simp [he]
  rw [abs_div,abs_of_pos e,div_le_one e]
  exact ⟨h,by field_simp⟩

theorem face_data (x y z : ℝ) :
    let ρ := max (max |x| |y|) |z|
    ∃ f < 6, ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ ∀ X : ℕ → ℝ,
      X 2 = u → X 3 = v → X 4 = ρ →
      (rootBox f).rR X 0 = x ∧ (rootBox f).rR X 1 = y ∧ (rootBox f).rR X 2 = z := by
  intro ρ
  obtain ⟨hx,ex⟩ := axis (show |x| ≤ ρ from (le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨hy,ey⟩ := axis (show |y| ≤ ρ from (le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨hz,ez⟩ := axis (show |z| ≤ ρ from le_max_right _ _)
  have hh : ρ = |x| ∨ ρ = |y| ∨ ρ = |z| := by
    rcases max_choice (max |x| |y|) |z| with e|e
    · rw [show ρ = _ from e,← or_assoc]; exact Or.inl (max_choice _ _)
    · exact Or.inr (Or.inr e)
  rcases hh with h|h|h
  · rcases le_total 0 x with ha|ha
    · refine ⟨0,by decide,_,_,hy,hz,?_⟩
      rw [abs_of_nonneg ha] at h
      intro X h2 h3 h4
      norm_num [Box.rR,rootBox,Box.cR,Box.faceSgn,h2,h3,h4,ey,ez]
      exact h
    · refine ⟨1,by decide,_,_,hy,hz,?_⟩
      rw [abs_of_nonpos ha] at h
      intro X h2 h3 h4
      norm_num [Box.rR,rootBox,Box.cR,Box.faceSgn,h2,h3,h4,ey,ez]
      linarith
  · rcases le_total 0 y with ha|ha
    · refine ⟨2,by decide,_,_,hx,hz,?_⟩
      rw [abs_of_nonneg ha] at h
      intro X h2 h3 h4
      norm_num [Box.rR,rootBox,Box.cR,Box.faceSgn,h2,h3,h4,ex,ez]
      exact h
    · refine ⟨3,by decide,_,_,hx,hz,?_⟩
      rw [abs_of_nonpos ha] at h
      intro X h2 h3 h4
      norm_num [Box.rR,rootBox,Box.cR,Box.faceSgn,h2,h3,h4,ex,ez]
      linarith
  · rcases le_total 0 z with ha|ha
    · refine ⟨4,by decide,_,_,hx,hy,?_⟩
      rw [abs_of_nonneg ha] at h
      intro X h2 h3 h4
      norm_num [Box.rR,rootBox,Box.cR,Box.faceSgn,h2,h3,h4,ex,ey]
      exact h
    · refine ⟨5,by decide,_,_,hx,hy,?_⟩
      rw [abs_of_nonpos ha] at h
      intro X h2 h3 h4
      norm_num [Box.rR,rootBox,Box.cR,Box.faceSgn,h2,h3,h4,ex,ey]
      linarith

theorem no_passage (hc : ∀ f < 6, Certified (rootBox f)) {p q x y z : ℝ}
    (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1)
    (hx : |x| ≤ 27/64) (hy : |y| ≤ 27/64) (hz : |z| ≤ 27/64) :
    ¬ Passage p q x y z := by
  obtain ⟨f,hf,u,v,hu,hv,he⟩ := face_data x y z
  let ρ := max (max |x| |y|) |z|
  let X := fun i : ℕ => [p,q,u,v,ρ].getD i 0
  have hr : 0 ≤ ρ := (abs_nonneg z).trans (le_max_right _ _)
  have hr' : ρ ≤ 27/64 := max_le (max_le hx hy) hz
  have hm : (rootBox f).InBox X := by
    intro i hi
    interval_cases i <;> norm_num [rootBox,Box.l,Box.h,X,List.getD] <;>
      constructor <;> linarith [(abs_le.mp hu).1,(abs_le.mp hu).2,(abs_le.mp hv).1,(abs_le.mp hv).2]
  obtain ⟨a,b,c⟩ := he X rfl rfl rfl
  obtain ⟨t,ht⟩ := hc f hf
  have h := Tree.check_sound ht hm hqp
  rw [a,b,c] at h
  exact h
end
end SnubCube.FD
end
