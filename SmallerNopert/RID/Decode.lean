module
public import Lean.ToExpr
public import SmallerNopert.RID.Plan
public meta import SmallerNopert.RID.Plan
public import Mathlib.Tactic.Eval

namespace SmallerNopert.RID
public section
deriving instance Lean.ToExpr for I
deriving instance Lean.ToExpr for Form
deriving instance Lean.ToExpr for Gap
deriving instance Lean.ToExpr for Plane
deriving instance Lean.ToExpr for Test
deriving instance Lean.ToExpr for Tree
deriving instance Lean.ToExpr for Params

meta def decode : Nat → List Char → Option (Tree × List Char)
  | 0, _ | _, [] => none
  | n+1, c::cs => do
    if c == '!' then return (.switch,cs)
    if !c.isDigit then return (.contact (c.toNat - 97),cs)
    let (l,xs) ← decode n cs
    let (r,ys) ← decode n xs
    return (.split (c.toNat - 48) l r,ys)

meta def tree (m : Chart) (j : Nat) : Tree :=
  match decode 100 (plans m)[j]!.2.2.2.toList with
  | some (t,[]) => t
  | _ => .switch

end
end SmallerNopert.RID
