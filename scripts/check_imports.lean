import NopertsRoundup
import Lean

/- Run with `lake env lean scripts/check_imports.lean` after `lake build`.
   Inspect Lean's import graph, including private and meta imports. -/
open Lean

-- The two achiral proofs are self-contained. The other solids share some
-- geometry and checker code, but each proof owns its certificates.
private def proofOnly (m : Name) : Bool :=
  match m.getRoot with
  | `Rhombicosidodecahedron | `DeltoidalHexecontahedron => true
  | `SnubCube | `SnubDodecahedron | `PentagonalHexecontahedron =>
    m == m.getRoot || (m.getRoot ++ `Certificates).isPrefixOf m
  | _ => false

run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames, data in env.header.moduleData do
    for dep in data.imports do
      let solid := dep.module.getRoot
      if proofOnly dep.module && m.getRoot != solid then
        unless m == `NopertsRoundup && dep.module == solid do
          throwError "{m} imports {dep.module} outside the {solid} proof"
