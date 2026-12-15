module
public import SnubCube.Check
public meta import SnubCube.Check
public meta import SnubCube.Plan
public meta import Lean.Elab.Command
public meta import Lean.AddDecl

/- Adapted from NopertTriakisTetrahedron's FDKernel/Prove.lean (Apache-2.0).
The split skeleton assigns subtrees to workers. Each worker submits the
literal checker input and a proof by reflexivity to the kernel. -/
namespace SnubCube.FD
open Lean Elab

meta section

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

private def termE (t : FD.Term) : Expr :=
  let w := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Int) (mkConst ``Int)
    (intE t.w.1) (intE t.w.2)
  mkApp2 (mkConst ``FD.Term.mk) w (mkRawNatLit t.s)

private def treeE : Tree → Expr
  | .split i l r => mkApp3 (mkConst ``Tree.split) (mkRawNatLit i) (treeE l) (treeE r)
  | .hole => mkConst ``Tree.hole
  | .dom => mkConst ``Tree.dom
  | .cert ts => mkApp (mkConst ``Tree.cert) (listE ``FD.Term (ts.map termE))

private def leaves : Tree → Nat
  | .split _ l r => leaves l + leaves r
  | _ => 1

private def declare (name : Name) (box proof : Expr) : CoreM Unit :=
  addDecl <| .thmDecl {
    name, levelParams := [], type := mkApp (mkConst ``Certified) box, value := proof }

private def reflTrue := mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true)

private def join (b : Box) (i : Nat) (l r : Expr) : Expr :=
  mkApp5 (mkConst ``certified_split) (boxE b) (mkRawNatLit i) reflTrue l r

/-- Separate declarations let the kernel release its reduction cache between
chunks. Using literal boxes means a join only needs to compute one split. -/
private def proveTree (name : Name) (b : Box) (t : Tree) : CoreM Expr := do
  if let .split i l r := t then
    if leaves t > 16 then
      let (x,y) := b.split i
      return join b i (← proveTree (name.num 0) x l) (← proveTree (name.num 1) y r)
  let box := boxE b
  declare name box (mkApp3 (mkConst ``certified_chunk) box (treeE t) reflTrue)
  return mkConst name

private def term? (s : String) : Option FD.Term := do
  let [i,x,y] := s.splitOn ":" | none
  return ⟨(← x.toInt?, ← y.toInt?), ← i.toNat?⟩

private def readTree : Nat → List String → Option (Tree × List String)
  | 0, _ | _, [] => none
  | n+1, s::ss => do
    if s == "H" then return (.hole, ss)
    if s == "D" then return (.dom, ss)
    let rest := (s.drop 1).toString
    if s.startsWith "C" then
      let terms ← ((rest.splitOn ",").filter (· != "")).mapM term?
      return (.cert terms, ss)
    let (l,ss) ← readTree n ss
    let (r,ss) ← readTree n ss
    return (.split (← rest.toNat?) l r, ss)

private def walk (worker : Option Nat) (f : Nat) :
    Nat → Box → List String → List String → CoreM (Expr × List String × List String)
  | 0, _, _, _ | _, _, [], _ => throwError "bad skeleton"
  | d+1, b, s::ss, data => do
    let some i := (s.drop 1).toString.toNat? | throwError "bad node"
    if s.startsWith "S" then
      let (x,y) := b.split i
      let (l,ss,data) ← walk worker f d x ss data
      let (r,ss,data) ← walk worker f d y ss data
      return (join b i l r,ss,data)
    let name := `SnubCube.FD ++ Name.mkSimple s!"piece_{f}_{ss.length}"
    if worker == some i then
      let some (t,data) := readTree 80 data | throwError "invalid subtree"
      let proof ← proveTree (mkPrivateName (← getEnv) (name.str "chunk")) b t
      withExporting <| declare name (boxE b) proof
      return (mkConst name,ss,data)
    return (mkConst name,ss,data)

elab "snub_batch " k:num s:str : command => Command.liftCoreM do
  let mut data := s.getString.splitOn " "
  for f in [:6] do
    let (_,_,rest) ← walk (some k.getNat) f 80 (rootBox f) (skeleton[f]!.splitOn " ") data
    data := rest
  unless data.isEmpty do throwError "unused certificate data"

elab "snub_roots" : command => Command.liftCoreM do
  for f in [:6] do
    let (proof,_,_) ← walk none f 80 (rootBox f) (skeleton[f]!.splitOn " ") []
    withExporting <| declare (`SnubCube.FD ++ Name.mkSimple s!"root_{f}")
      (mkApp (mkConst ``rootBox) (mkRawNatLit f)) proof

end
end SnubCube.FD
