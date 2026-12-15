module
public import SmallerNopert.RID.Forms

@[expose] public section
namespace SmallerNopert.RID
open Matrix Cayley Noperthedron
open scoped Matrix
abbrev Z := Vec Golden

/-- The two tilted charts use the same 36 degree rotation around a fivefold axis.
All frame entries are scaled by 20. -/
def anchor : Chart → Matrix (Fin 3) (Fin 3) Golden
  | .diagonal => (20:Golden) • 1
  | _ => !![⟨5,5⟩,-10,⟨5,-5⟩; 10,⟨15,1⟩,⟨5,-3⟩; ⟨-5,5⟩,⟨5,-3⟩,⟨10,4⟩]

def N : Chart → Z
  | .diagonal => ![⟨10,-2⟩,⟨-10,6⟩,20]
  | .lower => ![0,⟨-40,20⟩,20]
  | .upper => ![0,10,20]

def X : Chart → Z
  | .diagonal => ![-20,⟨10,-10⟩,0]
  | _ => ![20,0,0]

def Y : Chart → Z
  | .diagonal => ![⟨10,-10⟩,20,0]
  | .lower => ![0,85,0]
  | .upper => ![0,30,0]

def J : Chart → Z
  | .diagonal => ![-20,⟨10,-10⟩,⟨30,-10⟩]
  | _ => ![20,0,0]

def K : Chart → Z
  | .diagonal => Y .diagonal
  | .lower => ![0,20,⟨40,-20⟩]
  | .upper => ![0,20,-10]

def outerPt (j : Fin 60) : Z := (20:Golden) • vZ j

structure Contact where
  i : Fin 60
  j : Fin 60
  k : Fin 5
deriving Inhabited

def axis (m : Chart) (w : Contact) : Z :=
  let t := outerPt w.j
  let d := if hk : w.k.val < 4 then t - outerPt (Support.adjacent w.j ⟨_,hk⟩)
    else ![-t 1,t 0,0]
  if Golden.nonneg (cp d (N m) ⬝ᵥ t) then d else -d

def makePlane (m : Chart) (d t : Z) : Plane Golden :=
  ⟨cp d (N m) ⬝ᵥ t,cp d (X m) ⬝ᵥ t,cp d (Y m) ⬝ᵥ t⟩

def makeTest (m : Chart) (w : Contact) : Test Golden :=
  let d := axis m w
  let t := outerPt w.j
  let p := anchor m *ᵥ vZ w.i
  let g (n : Z) := form (J m) (K m) (N m) (cp d n) p t
  ⟨⟨g (N m),g (X m),g (Y m)⟩,makePlane m d t,
    (List.finRange 4).map fun k => makePlane m d (t - outerPt (Support.adjacent w.j k))⟩

noncomputable section

abbrev ev := applyVec Golden.valHom

def view (m : Chart) (v : Params ℝ) (h : ℝ) : V :=
  ev (N m) + (h*alpha m v) • ev (X m) + (h*v.b) • ev (Y m)

def shift (m : Chart) (v : Params ℝ) (h : ℝ) : V :=
  (h*v.s/20) • mix (ev (J m)) (ev (K m)) (ev (N m)) v

def base (m : Chart) := (1/20:ℝ) • evalM (anchor m)

theorem plane_eval (m : Chart) (v : Params ℝ) (h : ℝ) (d t : Z) :
    ((makePlane m d t).map Golden.valHom).eval (h*alpha m v) (h*v.b) =
      cp (ev d) (view m v h) ⬝ᵥ ev t := by
  rw [view,normal_eval]
  simp [makePlane,Plane.map,Plane.eval,ev,applyVec,cp,dotProduct,Fin.sum_univ_three]

theorem ev_outer (j : Fin 60) : ev (outerPt j) = (1600:ℝ) • (vertex j).ofLp := by
  funext a
  simp [ev,applyVec,outerPt,vertex,map_ofNat]
  ring

theorem ev_inner (m : Chart) (i : Fin 60) :
    ev (anchor m *ᵥ vZ i) = (1600:ℝ) • (base m *ᵥ (vertex i).ofLp) := by
  funext a
  simp [ev,applyVec,base,vertex,mulVec,dotProduct,Fin.sum_univ_three,evalM]
  ring

theorem gap_eval (m : Chart) (v : Params ℝ) (h : ℝ) (w : Contact) :
    let g := ((makeTest m w).gap.map Golden.valHom).eval v (h*v.s) (h*alpha m v) (h*v.b)
    let D := shift m v h
    let u := cp (ev (axis m w)) (view m v h)
    g = 400*denom D*1600 * (u ⬝ᵥ ((cayV D * base m) *ᵥ (vertex w.i).ofLp - (vertex w.j).ofLp)) := by
  simp only [makeTest,Gap.map,Gap.eval,form_map,cp_map,form_eval]
  unfold shift view

  rw [normal_eval]
  simp only [ev_inner,ev_outer,mulVec_smul,← smul_sub,dotProduct_smul,smul_eq_mul,mulVec_mulVec]
  ring

end
end SmallerNopert.RID
end
