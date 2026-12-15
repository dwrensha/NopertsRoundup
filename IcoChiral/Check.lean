module
public import SnubCube.Check

/-! Certificates for chiral icosahedral orbits. The arithmetic on the
rotation box uses the snub cube's five-variable Bernstein checker.
Four packed comparisons per term check the outer support. -/
@[expose] public section
namespace IcoChiral
open SnubCube.FD

def base : Nat := 2^144
def bias : Int := 2^143
def limit : Int := 10^17
def scale : Int := 10^16

def pack (vs : List V3) (f : V3 → Int) : Int :=
  vs.foldr (fun v acc => f v + (base:Int)*acc) 0

structure Grid where
  vs : List V3
  n : Nat
  px : Int
  py : Int
  pz : Int
  ones : Int

structure Row where
  term : Term
  h00 : Int
  h10 : Int
  h01 : Int
  h11 : Int

def mass (t : Term) : Int := t.w.1.natAbs + (t.w.2.natAbs : Int)

/-- Each lane is the slack in one support inequality, biased so the top
bit certifies its sign. Allow a coordinate error of one unit at both ends
of each comparison, except for a vertex compared with itself. -/
def test (g : Grid) (t : Term) (d p q h : Int) : Bool :=
  let a := -t.w.1*p - t.w.2*q
  let b := t.w.1*d
  let c := t.w.2*d
  let E := 4*mass t*d
  let u := (bias+h-E)*g.ones - a*g.px - b*g.py - c*g.pz + E*(base:Int)^t.s
  let mask := (bias*g.ones).toNat
  decide ((h.natAbs:Int) + (E.natAbs:Int) +
    limit*((a.natAbs:Int) + b.natAbs + c.natAbs) < bias) &&
    ((u.toNat &&& mask) == mask)

def rowOK (g : Grid) (b : Box) (r : Row) : Bool :=
  let p := b.A 0
  let q := b.A 1
  let d := (b.den:Int)
  decide (r.term.w ≠ (0,0) ∧ r.term.s < g.n) &&
  test g r.term d p q r.h00 && test g r.term d (p+b.B 0) q r.h10 &&
  test g r.term d p (q+b.B 1) r.h01 && test g r.term d (p+b.B 0) (q+b.B 1) r.h11

def outer (rs : List Row) : Ex :=
  .add (.mul (.aff 0 (rs.map Row.h00).sum (rs.map Row.h10).sum) (.aff 1 1 0))
       (.mul (.aff 0 (rs.map Row.h01).sum (rs.map Row.h11).sum) (.aff 1 0 1))

def radius (b : Box) : Ex :=
  .mul (b.hom 4) (.smul b.den (.mul (one1 2) (one1 3)))

/-- Subtract a safety margin proportional to the rotation radius. At
radius zero the two instances of the same vertex cancel exactly. -/
def gap (g : Grid) (b : Box) (rs : List Row) : Ex :=
  let ts := rs.map Row.term
  let v := b.viewH
  let l := b.liftH
  let one := l.1
  let r := l.2
  let S := ts.map fun t => g.vs.getD t.s (0,0,0)
  let α := wsum (ts.map (·.w.1)) S
  let β := wsum (ts.map (·.w.2)) S
  let da : E3 → Ex := fun X => Ex.add (.smul (-1) (.mul v.1 X.1)) (.mul v.2.2 X.2.1)
  let db : E3 → Ex := fun X => Ex.add (.smul (-1) (.mul v.2.1 X.1)) (.mul v.2.2 X.2.2)
  let cc : V3 → V3 → Ex := fun X Y =>
    Ex.add (.add (.smul (-X.1) v.1) (.smul (-Y.1) v.2.1)) (.smul (X.2.1 + Y.2.2) v.2.2)
  let rx : V3 → E3 := fun X =>
    (Ex.add (.smul X.2.2 r.2.1) (.smul (-X.2.1) r.2.2),
     Ex.add (.smul X.1 r.2.2) (.smul (-X.2.2) r.1),
     Ex.add (.smul X.2.1 r.1) (.smul (-X.1) r.2.1))
  let one2 := Ex.mul one one
  let rr := dotE r r
  let quad := Ex.add (.mul (da r) (dotC r α)) (.mul (db r) (dotC r β))
  let lin := Ex.mul one (.add (da (rx α)) (db (rx β)))
  let err := Ex.smul (32*(ts.map mass).sum) (.mul v.2.2 (.mul one (radius b)))
  ((Ex.add (.add (.mul (one2.sub rr) (cc α β)) (.smul 2 quad)) (.smul 2 lin)).sub
    (.mul (.add one2 rr) (outer rs))).sub err

def cert (g : Grid) (b : Box) (rs : List Row) : Bool :=
  !rs.isEmpty && rs.all (rowOK g b) &&
  ((rs.map (fun r => r.term.w.1)).sum == 0) && ((rs.map (fun r => r.term.w.2)).sum == 0) &&
  (gap g b rs).nonneg

def lower (b : Box) (i : Nat) : Rat := max 0 (max (b.l i) (-b.h i))

def lengths (b : Box) : Fin 3 → Rat :=
  let a := lower b 2
  let c := lower b 3
  match b.face / 2 with
  | 0 => fun i => if i = 0 then 1 else if i = 1 then a else c
  | 1 => fun i => if i = 0 then a else if i = 1 then 1 else c
  | _ => fun i => if i = 0 then a else if i = 1 then c else 1

def outRot (b : Box) (i : Fin 3) : Bool :=
  decide (0 ≤ b.l 4 ∧ 61804 < (161803*lengths b i + 100000*lengths b (i+2))*b.l 4)

def outView (b : Box) : Bool :=
  decide (100000 < 261803*b.l 0 + 161803*b.l 1)

inductive Tree where
  | split (i : Nat) (l r : Tree)
  | rot (i : Fin 3)
  | dom
  | leaf (rs : List Row)

def Tree.ok (g : Grid) (b : Box) : Tree → Bool
  | .split i l r => l.ok g (b.split i).1 && r.ok g (b.split i).2
  | .rot i => outRot b i
  | .dom => outView b
  | .leaf rs => cert g b rs

def Checked (g : Grid) (b : Box) : Prop := ∃ t : Tree, t.ok g b = true

theorem chunk (g : Grid) (b : Box) (t : Tree) (h : t.ok g b = true) : Checked g b := ⟨t,h⟩

theorem join (g : Grid) (b : Box) (i : Nat)
    (hl : Checked g (b.split i).1) (hr : Checked g (b.split i).2) : Checked g b := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  exact ⟨.split i l r,by simp [Tree.ok,hl,hr]⟩

def root (f : Nat) : Box := ⟨f,[0,0,-1,-1,0],[25/64,5/8,1,1,25/64]⟩

end IcoChiral
end
