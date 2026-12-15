module

@[expose] public section

/-!
# Certificates at the additional contact configurations of the regular RID

The view is affine in two parameters, while the numerator of a rotated
vertex is quadratic in the other three. The checker keeps these degrees
separate until the two nonnegative scale parameters have been factored out.
-/

namespace SmallerNopert.RID

def unit : Int := 2^48

structure I where
  lo : Int
  hi : Int
deriving Inhabited, BEq

def pt (x : Int) : I := ⟨x*unit,x*unit⟩
def I.add (p q : I) : I := ⟨p.lo+q.lo,p.hi+q.hi⟩
def I.neg (p : I) : I := ⟨-p.hi,-p.lo⟩
def I.mul (p q : I) : I :=
  let a := p.lo*q.lo
  let b := p.lo*q.hi
  let c := p.hi*q.lo
  let d := p.hi*q.hi
  ⟨min (min a b) (min c d) / unit, -(-max (max a b) (max c d) / unit)⟩

instance : Add I := ⟨I.add⟩
instance : Mul I := ⟨I.mul⟩
instance : Neg I := ⟨I.neg⟩

def I.sq (p : I) : I := ⟨max 0 (p*p).lo,(p*p).hi⟩

inductive Chart where | diagonal | lower | upper
deriving Inhabited, BEq, DecidableEq

def Chart.height : Chart → I
  | .lower => ⟨0, -(-unit / 24)⟩
  | _ => ⟨0, unit / 16⟩

/-- On the diagonal the transverse coordinates are just the rotation.
On the two other charts the first view coordinate is transverse as well. -/
structure Params (R : Type) where
  s : R
  a : R
  b : R
  x : R
  y : R
  z : R
deriving Inhabited

abbrev Box := Params I

def Params.get {R} (p : Params R) (i : Nat) : R :=
  match i with
  | 0 => p.s | 1 => p.a | 2 => p.b | 3 => p.x | 4 => p.y | _ => p.z

def Params.set {R} (p : Params R) (i : Nat) (v : R) : Params R :=
  match i with
  | 0 => {p with s := v} | 1 => {p with a := v} | 2 => {p with b := v}
  | 3 => {p with x := v} | 4 => {p with y := v} | _ => {p with z := v}

def split (p : Box) (i : Nat) (right : Bool) : Box :=
  let l := p.get i
  let m := (l.lo+l.hi)/2
  p.set i (if right then ⟨m,l.hi⟩ else ⟨l.lo,m⟩)

structure Form (R : Type) where
  c : R
  x : R
  y : R
  z : R
  xx : R
  xy : R
  xz : R
  yy : R
  yz : R
  zz : R
deriving Inhabited

structure Gap (R : Type) where
  base : Form R
  a : Form R
  b : Form R
deriving Inhabited

structure Plane (R : Type) where
  c : R
  a : R
  b : R
deriving Inhabited

structure Test (R : Type) where
  gap : Gap R
  top : Plane R
  neighbors : List (Plane R)
deriving Inhabited

def lin (p : Box) (f : Form I) := f.x*p.x + f.y*p.y + f.z*p.z
def quad (p : Box) (f : Form I) :=
  f.xx*p.x.sq + f.xy*(p.x*p.y) + f.xz*(p.x*p.z) +
    f.yy*p.y.sq + f.yz*(p.y*p.z) + f.zz*p.z.sq

def weight (m : Chart) (p : Box) : I :=
  if m == .diagonal then p.a else p.s*p.a

def plane (m : Chart) (p : Box) (f : Plane I) : I :=
  f.c + m.height*(f.a*weight m p + f.b*p.b)

def bound (m : Chart) (p : Box) (f : Gap I) : I :=
  let h := m.height
  let u := weight m p
  let v := p.b
  let t := lin p f.a*u + lin p f.b*v +
    p.s*(quad p f.base + h*(quad p f.a*u + quad p f.b*v))
  let l := lin p f.base + h*t
  f.base.c + h*(if m == .diagonal then f.a.c*p.a + f.b.c*v + p.s*l
    else f.b.c*v + p.s*(f.a.c*p.a+l))

def passes (m : Chart) (p : Box) (w : Test I) : Bool :=
  decide (0 ≤ (bound m p w.gap).lo) && decide (0 < (plane m p w.top).lo) &&
    w.neighbors.all (fun f => decide (0 ≤ (plane m p f).lo))

/-- On the upper chart a half-turn about the view and an inner symmetry
give another representation. We use the one with smaller Cayley radius. -/
def better (p : Box) : I :=
  let t := pt 3*p.b;
  -(pt 4*t)*p.s*p.x + p.s.sq*p.a*(pt 10*p.y + -(pt 4*p.a)) + -(t.sq)

inductive Tree where
  | split (axis : Nat) (left right : Tree)
  | contact (index : Nat)
  | switch

def check (tests : List (Test I)) (m : Chart) (p : Box) : Tree → Bool
  | .split i l r => check tests m (split p i false) l && check tests m (split p i true) r
  | .contact i => passes m p (tests.getD i default)
  | .switch => m == .upper && decide (0 < (better p).lo)

end SmallerNopert.RID
end
