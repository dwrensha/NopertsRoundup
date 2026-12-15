module
public import IcoChiral.Check
public meta import IcoChiral.Check
public meta import Lean.Elab.Command
public meta import Lean.AddDecl

/- Adapted from NopertTriakisTetrahedron's FDKernel/Prove.lean (Apache-2.0).
The split skeleton assigns subtrees to workers. Each worker submits the
literal checker input and a proof by reflexivity to the kernel. -/
namespace IcoChiral
open SnubCube.FD
open Lean Elab

@[expose] public def turn (i : Nat) := Tree.rot (Fin.ofNat 3 i)

public meta section

structure Job where
  grid : Grid
  gridName : Name
  ns : Name
  skeleton : Array String

private def intE : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

private def listE (ty : Name) (xs : List Expr) : Expr :=
  xs.foldr (fun x t => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ty) x t)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ty))

private def ratE (x : Rat) : Expr :=
  mkApp2 (mkConst ``mkRat) (intE x.num) (mkRawNatLit x.den)

private def boxE (b : Box) : Expr :=
  mkApp3 (mkConst ``Box.mk) (mkRawNatLit b.face)
    (listE ``Rat (b.lo.map ratE)) (listE ``Rat (b.hi.map ratE))

private def termE (t : SnubCube.FD.Term) : Expr :=
  let w := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Int) (mkConst ``Int)
    (intE t.w.1) (intE t.w.2)
  mkApp2 (mkConst ``SnubCube.FD.Term.mk) w (mkRawNatLit t.s)

private def rowE (r : Row) : Expr :=
  mkApp5 (mkConst ``Row.mk) (termE r.term) (intE r.h00) (intE r.h10) (intE r.h01) (intE r.h11)

private def treeE : Tree → Expr
  | .split i l r => mkApp3 (mkConst ``Tree.split) (mkRawNatLit i) (treeE l) (treeE r)
  | .rot i => mkApp (mkConst ``turn) (mkRawNatLit i.val)
  | .dom => mkConst ``Tree.dom
  | .leaf rs => mkApp (mkConst ``Tree.leaf) (listE ``Row (rs.map rowE))

private def leaves : Tree → Nat
  | .split _ l r => leaves l + leaves r
  | _ => 1

private def declare (g : Expr) (name : Name) (box proof : Expr) : CoreM Unit :=
  addDecl <| .thmDecl {
    name, levelParams := [], type := mkApp2 (mkConst ``Checked) g box, value := proof }

private def reflTrue := mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true)

private def combine (g : Expr) (b : Box) (i : Nat) (l r : Expr) : Expr :=
  mkApp5 (mkConst ``IcoChiral.join) g (boxE b) (mkRawNatLit i) l r

/-- Separate declarations let the kernel release its reduction cache between
chunks. Using literal boxes means a join only needs to compute one split. -/
private def proveTree (g : Expr) (name : Name) (b : Box) (t : Tree) : CoreM Expr := do
  if let .split i l r := t then
    if leaves t > 16 then
      let (x,y) := b.split i
      return combine g b i (← proveTree g (name.num 0) x l) (← proveTree g (name.num 1) y r)
  let box := boxE b
  declare g name box (mkApp4 (mkConst ``chunk) g box (treeE t) reflTrue)
  return mkConst name

private def term? (s : String) : Option SnubCube.FD.Term := do
  let [i,x,y] := s.splitOn ":" | none
  return ⟨(← x.toInt?, ← y.toInt?), ← i.toNat?⟩

/-- Guess the tight support bounds by enumeration. Only the conclusions
of the packed inequalities are used by the proof. -/
private def makeRow (g : Grid) (b : Box) (t : SnubCube.FD.Term) : Row :=
  let p := b.A 0
  let q := b.A 1
  let d := (b.den : Int)
  let h := fun p q =>
    let a := -t.w.1*p-t.w.2*q
    let c := t.w.1*d
    let e := t.w.2*d
    let margin := 4*mass t*d
    g.vs.zipIdx.foldl (fun m (X,i) =>
      max m (a*X.1+c*X.2.1+e*X.2.2 + if i = t.s then 0 else margin)) 0
  ⟨t,h p q,h (p+b.B 0) q,h p (q+b.B 1),h (p+b.B 0) (q+b.B 1)⟩

private def readTree (g : Grid) : Nat → Box → List String → Option (Tree × List String)
  | 0, _, _ | _, _, [] => none
  | n+1, b, s::ss => do
    if s == "D" then return (.dom, ss)
    let rest := (s.drop 1).toString
    if s.startsWith "R" then return (.rot (Fin.ofNat 3 (← rest.toNat?)),ss)
    if s.startsWith "C" then
      let terms ← ((rest.splitOn ",").filter (· != "")).mapM term?
      return (.leaf (terms.map (makeRow g b)), ss)
    let i ← rest.toNat?
    let (l,ss) ← readTree g n (b.split i).1 ss
    let (r,ss) ← readTree g n (b.split i).2 ss
    return (.split i l r, ss)

private def walk (job : Job) (worker : Option Nat) (f : Nat) :
    Nat → Box → List String → List String → CoreM (Expr × List String × List String)
  | 0, _, _, _ | _, _, [], _ => throwError "bad skeleton"
  | d+1, b, s::ss, data => do
    let some i := (s.drop 1).toString.toNat? | throwError "bad node"
    if s.startsWith "S" then
      let (x,y) := b.split i
      let (l,ss,data) ← walk job worker f d x ss data
      let (r,ss,data) ← walk job worker f d y ss data
      return (combine (mkConst job.gridName) b i l r,ss,data)
    let name := job.ns ++ Name.mkSimple s!"piece_{f}_{ss.length}"
    if worker == some i then
      let some (t,data) := readTree job.grid 80 b data | throwError "invalid subtree"
      let proof ← proveTree (mkConst job.gridName) (mkPrivateName (← getEnv) (name.str "chunk")) b t
      withExporting <| declare (mkConst job.gridName) name (boxE b) proof
      return (mkConst name,ss,data)
    return (mkConst name,ss,data)

def batch (job : Job) (k : Nat) (s : String) : Command.CommandElabM Unit := Command.liftCoreM do
  let mut data := s.splitOn " "
  for f in [:6] do
    let (_,_,rest) ← walk job (some k) f 80 (root f) (job.skeleton[f]!.splitOn " ") data
    data := rest
  unless data.isEmpty do throwError "unused certificate data"

def finish (job : Job) : Command.CommandElabM Unit := Command.liftCoreM do
  for f in [:6] do
    let (proof,_,_) ← walk job none f 80 (root f) (job.skeleton[f]!.splitOn " ") []
    withExporting <| declare (mkConst job.gridName) (job.ns ++ Name.mkSimple s!"root_{f}")
      (mkApp (mkConst ``root) (mkRawNatLit f)) proof

end
end IcoChiral
