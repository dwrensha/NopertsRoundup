module

/- Adapted from NopertTriakisTetrahedron, FDChecker.lean (Apache-2.0).
The view is (1,p,q), the relative Cayley vector is ρ times a point
on one of the six faces of the cube. Box coordinates are p,q,a,b,ρ.
All arithmetic executed by the kernel is integral after clearing denominators. -/

@[expose] public section
namespace SnubCube.FD

local notation "ℕ" => Nat
local notation "ℤ" => Int
local notation "ℚ" => Rat

abbrev V3 := ℤ × ℤ × ℤ

/-- The orbit of (t,1,-t²). The three arguments stand for 1,t,t². -/
def orbit {R : Type} [Neg R] (d t u : R) : List (R × R × R) :=
  [(t,d,-u),(t,-d,u),(-t,d,u),(-t,-d,-u),
   (t,u,d),(t,-u,-d),(-t,u,-d),(-t,-u,d),
   (d,t,u),(d,-t,-u),(-d,t,-u),(-d,-t,u),
   (d,u,-t),(d,-u,t),(-d,u,t),(-d,-u,-t),
   (u,t,-d),(u,-t,d),(-u,t,d),(-u,-t,-d),
   (u,d,t),(u,-d,-t),(-u,d,-t),(-u,-d,t)]

/-- Three integer models enclosing the algebraic seed after scaling. -/
def models : List (List V3) :=
  let d : Int := 1000000000000
  let t : Int := 1839286755214
  let u : Int := 3382975767906
  [orbit d t u, orbit d (t+1) u, orbit d t (u+1)]

structure Box where
  face : ℕ
  lo : List ℚ
  hi : List ℚ
deriving Repr, DecidableEq

namespace Box

def l (b : Box) (i : ℕ) : ℚ := b.lo.getD i 0
def h (b : Box) (i : ℕ) : ℚ := b.hi.getD i 0

def split (b : Box) (i : ℕ) : Box × Box :=
  let m := (b.l i + b.h i) / 2
  ({ b with hi := b.hi.set i m }, { b with lo := b.lo.set i m })

/-- The common denominator of the box: `xᵢ = (Aᵢ + Bᵢ tᵢ) / den`. -/
def den (b : Box) : ℕ :=
  (List.range 5).foldl (fun a i => Nat.lcm a (Nat.lcm (b.l i).den (b.h i).den)) 1

def A (b : Box) (i : ℕ) : ℤ := (b.l i).num * ((b.den / (b.l i).den : ℕ) : ℤ)
def B (b : Box) (i : ℕ) : ℤ := (b.h i).num * ((b.den / (b.h i).den : ℕ) : ℤ) - b.A i

end Box

structure Term where
  w : ℤ × ℤ
  s : ℕ
deriving Repr

/-- Polynomial expressions in `z₀ … z₄`. -/
inductive Ex where
  | c (k : ℤ)
  /-- `lo + w zᵢ` -/
  | aff (i : ℕ) (lo w : ℤ)
  | add (a b : Ex)
  | mul (a b : Ex)
  | smul (k : ℤ) (a : Ex)

namespace Ex

def sub (a b : Ex) : Ex := add a (smul (-1) b)

/-- The value at integers. -/
def val (Z : ℕ → ℤ) : Ex → ℤ
  | c k => k
  | aff i lo w => lo + w * Z i
  | add a b => a.val Z + b.val Z
  | mul a b => a.val Z * b.val Z
  | smul k a => k * a.val Z

/-- A bound for the sum of the absolute values of the coefficients. -/
def nrm : Ex → ℕ
  | c k => k.natAbs
  | aff _ lo w => lo.natAbs + w.natAbs
  | add a b => a.nrm + b.nrm
  | mul a b => a.nrm * b.nrm
  | smul k a => k.natAbs * a.nrm

/-- A bound for the degree in `zᵢ`. -/
def deg (i : ℕ) : Ex → ℕ
  | c _ => 0
  | aff j _ _ => if j = i then 1 else 0
  | add a b => max (a.deg i) (b.deg i)
  | mul a b => a.deg i + b.deg i
  | smul _ a => a.deg i

end Ex

/-- The number of coefficients of a polynomial in `n` variables of degrees `≤ ds`. -/
def blk : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 1
  | n + 1, ds => (ds 0 + 1) * blk n (fun i => ds (i + 1))

/-- The Kronecker point: `z₀ = T^{blk of the other variables}`, and so on. -/
def kron (T : ℕ) : ℕ → (ℕ → ℕ) → ℕ → ℤ
  | 0, _, _ => 0
  | n + 1, ds, 0 => ((T ^ blk n (fun i => ds (i + 1)) : ℕ) : ℤ)
  | n + 1, ds, i + 1 => kron T n (fun i => ds (i + 1)) i

/-- `H` in each of the `blk` base-`T` digits. -/
def offK (T H : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => H
  | n + 1, ds =>
    let B := T ^ blk n (fun i => ds (i + 1))
    ((List.range (ds 0 + 1)).map fun k => B ^ k * offK T H n (fun i => ds (i + 1))).sum

/-- Test the high bits of all digits at once. -/
def nnK (T H n : ℕ) (ds : ℕ → ℕ) (u : ℕ) : Bool :=
  let mask := offK T H n ds
  (u &&& mask) == mask

/-- Most leaves fit 128-bit digits. Keep a variable-width fallback for deeper boxes. -/
def Ex.bias (e : Ex) : ℕ :=
  if e.nrm < 2^127 then 2^127 else 2^(e.nrm.log2 + 1)

/-- All coefficients of the polynomial `e` are `≥ 0`: with `H > Σ |coefficients|` and `T = 2H`,
the packed value plus `H` in every digit has all its digits `≥ H`. -/
def Ex.nonneg (e : Ex) : Bool :=
  let H := e.bias
  let T := 2 * H
  let ds := fun i => e.deg i
  let u := e.val (kron T 5 ds) + (offK T H 5 ds : ℕ)
  decide (0 ≤ u) && nnK T H 5 ds u.toNat

abbrev E3 := Ex × Ex × Ex

/-- `1 + zᵢ` -/
def one1 (i : ℕ) : Ex := .aff i 1 1

/-- `den · xᵢ · (1 + zᵢ)` -/
def Box.hom (b : Box) (i : ℕ) : Ex := .aff i (b.A i) (b.A i + b.B i)

def Box.viewH (b : Box) : E3 :=
  (.mul (b.hom 0) (one1 1), .mul (one1 0) (b.hom 1),
    .smul b.den (.mul (one1 0) (one1 1)))

def Box.liftH (b : Box) : Ex × E3 :=
  let d : ℤ := b.den
  let o := one1
  let h := b.hom
  let ρ1 : Ex × Ex := (h 4, .smul d (o 4))
  let o23 := Ex.mul (o 2) (o 3)
  let cs : Ex := .smul ((if b.face % 2 = 0 then 1 else -1) * d) o23
  let c2 : Ex := .mul (h 2) (o 3)
  let c3 : Ex := .mul (o 2) (h 3)
  let c : E3 := match b.face / 2 with
    | 0 => (cs, c2, c3)
    | 1 => (c2, cs, c3)
    | _ => (c2, c3, cs)
  (.smul d (.mul ρ1.2 o23), .mul ρ1.1 c.1, .mul ρ1.1 c.2.1, .mul ρ1.1 c.2.2)

/-- `a·X` for a constant vector `X`. -/
def dotC (a : E3) (X : ℤ × ℤ × ℤ) : Ex :=
  .add (.add (.smul X.1 a.1) (.smul X.2.1 a.2.1)) (.smul X.2.2 a.2.2)

def dotE (a c : E3) : Ex := .add (.add (.mul a.1 c.1) (.mul a.2.1 c.2.1)) (.mul a.2.2 c.2.2)

/-- `Σₜ wₜ Xₜ` -/
def wsum (ws : List ℤ) (X : List (ℤ × ℤ × ℤ)) : ℤ × ℤ × ℤ :=
  ((ws.zip X).map fun wx => (wx.1 * wx.2.1, wx.1 * wx.2.2.1, wx.1 * wx.2.2.2)).foldr
    (fun a c => (a.1 + c.1, a.2.1 + c.2.1, a.2.2 + c.2.2)) (0, 0, 0)

/-- Support in direction (u,v) at a view corner (p,q)/d, scaled by d.
Including zero in the maximum only increases the upper bound. -/
def support (vs : List V3) (d p q : Int) (t : Term) : Int :=
  let a := -t.w.1*p - t.w.2*q
  let b := t.w.1*d
  let c := t.w.2*d
  vs.foldl (fun m v => max m (a*v.1 + b*v.2.1 + c*v.2.2)) 0

def bound (vs : List V3) (b : Box) (ts : List Term) (p q : Int) : Int :=
  (ts.map (support vs b.den p q)).sum

/-- Bilinear interpolation of the four corner maxima bounds the convex
outer support sum throughout the view rectangle. -/
def outerH (vs : List V3) (b : Box) (ts : List Term) : Ex :=
  let f := bound vs b ts
  let p := b.A 0
  let q := b.A 1
  let r := p+b.B 0
  let s := q+b.B 1
  .add (.mul (.aff 0 (f p q) (f r q)) (.aff 1 1 0))
       (.mul (.aff 0 (f p s) (f r s)) (.aff 1 0 1))

/-- Sum of the inner scores less the outer bound, after homogenizing
the view and relative rotation and clearing the Cayley denominator. -/
def gapE (b : Box) (ts : List Term) (vs : List V3) : Ex :=
  let v := b.viewH
  let l := b.liftH
  let one := l.1
  let r := l.2
  let S := ts.map fun t => vs.getD t.s (0,0,0)
  let α := wsum (ts.map (·.w.1)) S
  let β := wsum (ts.map (·.w.2)) S
  -- `a·X` and `b·X`
  let da : E3 → Ex := fun X => Ex.add (.smul (-1) (.mul v.1 X.1)) (.mul v.2.2 X.2.1)
  let db : E3 → Ex := fun X => Ex.add (.smul (-1) (.mul v.2.1 X.1)) (.mul v.2.2 X.2.2)
  -- `a·X + b·Y` for constant vectors
  let cc : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → Ex := fun X Y =>
    Ex.add (.add (.smul (-X.1) v.1) (.smul (-Y.1) v.2.1)) (.smul (X.2.1 + Y.2.2) v.2.2)
  -- `r × X` for a constant vector
  let rx : (ℤ × ℤ × ℤ) → E3 := fun X =>
    (Ex.add (.smul X.2.2 r.2.1) (.smul (-X.2.1) r.2.2),
     Ex.add (.smul X.1 r.2.2) (.smul (-X.2.2) r.1),
     Ex.add (.smul X.2.1 r.1) (.smul (-X.1) r.2.1))
  let one2 := Ex.mul one one
  let rr := dotE r r
  let quad := Ex.add (.mul (da r) (dotC r α)) (.mul (db r) (dotC r β))
  let lin := Ex.mul one (.add (da (rx α)) (db (rx β)))
  ((Ex.add (.add (.mul (one2.sub rr) (cc α β)) (.smul 2 quad)) (.smul 2 lin)).sub
    (.mul (.add one2 rr) (outerH vs b ts)))

def certOKH (b : Box) (ts : List Term) : Bool :=
  !ts.isEmpty && ts.all (fun t => t.w ≠ (0,0) ∧ t.s < 24) &&
  ((ts.map (·.w.1)).sum == 0) && ((ts.map (·.w.2)).sum == 0) &&
  models.all fun vs => (gapE b ts vs).nonneg

def holeOK (b : Box) : Bool :=
  decide (b.face = 4 ∧ 9/32 + b.h 4 ≤ b.l 0 ∧ b.h 0 ≤ 1/2 ∧
    0 ≤ b.l 1 ∧ b.h 1 ≤ 1/64 ∧ 0 ≤ b.l 4 ∧ b.h 4 ≤ 3/16 ∧
    -1/128 ≤ b.l 2 * b.h 4 ∧ b.h 2 * b.h 4 ≤ 1/128 ∧
    -1/128 ≤ b.l 3 * b.h 4 ∧ b.h 3 * b.h 4 ≤ 1/128)

inductive Tree where
  | split (i : ℕ) (l r : Tree)
  | hole
  | dom
  | cert (ts : List Term)

def Tree.check (b : Box) : Tree → Bool
  | .split i l r => decide (i < 5) && l.check (b.split i).1 && r.check (b.split i).2
  | .hole => holeOK b
  | .dom => decide (b.h 0 < b.l 1)
  | .cert ts => certOKH b ts

/-- Each piece exports only the existence of an accepted tree. -/
def Certified (b : Box) : Prop := ∃ t : Tree, t.check b = true

theorem certified_chunk (b : Box) (t : Tree) (h : t.check b = true) : Certified b :=
  ⟨t, h⟩

theorem certified_split (b : Box) (i : ℕ) (hi : decide (i < 5) = true)
    (hl : Certified (b.split i).1) (hr : Certified (b.split i).2) : Certified b := by
  obtain ⟨l, hl⟩ := hl
  obtain ⟨r, hr⟩ := hr
  exact ⟨.split i l r, by simp [Tree.check, hi, hl, hr]⟩

def rootBox (f : ℕ) : Box :=
  ⟨f, [0,0,-1,-1,0], [1,1,1,1,27/64]⟩

end SnubCube.FD
