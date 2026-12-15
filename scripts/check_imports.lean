import NopertsRoundup
import Lean

/- Run with `lake env lean scripts/check_imports.lean` after `lake build`.
   Inspect Lean's import graph, including private and meta imports. -/
open Lean

private def owner (m : Name) : Option Name :=
  match m.getRoot with
  | `RID | `RIDKernel | `Rhombicosidodecahedron => some `Rhombicosidodecahedron
  | `Deltoidal | `DeltoidalKernel | `DeltoidalHexecontahedron => some `DeltoidalHexecontahedron
  | _ => none

-- Only the umbrella module may import either proof from outside its own modules.
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames, data in env.header.moduleData do
    for dep in data.imports do
      if let some solid := owner dep.module then
        unless owner m == some solid || (m == `NopertsRoundup && dep.module == solid) do
          throwError "{m} imports {dep.module} outside the {solid} proof"
