# Noperts Roundup

> **This project has moved to [Rupert.lean](https://github.com/dwrensha/Rupert.lean).**
>
> Rupert.lean incorporates all five negative proofs and now classifies all 31
> Platonic, Archimedean, and Catalan solids.
>
> This repository is preserved for historical reference. See Rupert.lean for
> the latest [proofs and documentation](https://github.com/dwrensha/Rupert.lean#negative-results)
> and [benchmarks](https://github.com/dwrensha/Rupert.lean#compile-times-and-tree-sizes).

Lean 4 proofs that specific convex polyhedra lack the
[Rupert property](Nopert/Geometry/Basic.lean). For each solid, the theorem
rules out any two rotations and planar translation that put one projection
strictly inside the other.

| Solid | Lake target and Lean import | Vertices | Proof |
| --- | --- | ---: | --- |
| Rhombicosidodecahedron (RID) | [`Rhombicosidodecahedron`](Rhombicosidodecahedron.lean) | [60](Rhombicosidodecahedron/Standard.lean) | [Proof notes](docs/rhombicosidodecahedron.md) |
| Deltoidal hexecontahedron | [`DeltoidalHexecontahedron`](DeltoidalHexecontahedron.lean) | [62](DeltoidalHexecontahedron/Standard.lean) | [Proof notes](docs/deltoidal-hexecontahedron.md) |
| Snub cube | [`SnubCube`](SnubCube.lean) | [24](SnubCube/Geometry.lean) | [Proof notes](docs/snub-cube.md) |
| Snub dodecahedron | [`SnubDodecahedron`](SnubDodecahedron.lean) | [60](SnubDodecahedron/Geometry.lean) | [Proof notes](docs/chiral-icosahedral.md#snub-dodecahedron) |
| Pentagonal hexecontahedron | [`PentagonalHexecontahedron`](PentagonalHexecontahedron.lean) | [92](PentagonalHexecontahedron/Geometry.lean) | [Proof notes](docs/chiral-icosahedral.md#pentagonal-hexecontahedron) |

## Related work

[Tom 7’s Noperts](https://github.com/tom7/noperts) includes Lean
verifications for the snub cube, snub dodecahedron, deltoidal hexecontahedron
and pentagonal hexecontahedron. Tom Murphy’s [snub cube notes](https://github.com/tom7/noperts/blob/3a6a43eb9092b857b850feb87c90975e6111b495/snub-cube.md)
helped us identify the continuous family of contacts in
[our proof](docs/snub-cube.md#exact-contacts).

For those four solids, Lean’s kernel checks Tom’s proof that valid
certificates rule out a Rupert passage. His [verifier](https://github.com/tom7/noperts/blob/3a6a43eb9092b857b850feb87c90975e6111b495/snub-cube.md#what-is-proved-and-what-is-verified)
checks the external certificate data using natively compiled Lean code.
That step relies on the Lean compiler and runtime.

Noperts Roundup gives kernel-only proofs for all five solids. The
certificates are embedded in the Lean sources, and Lean’s kernel checks
the certificate computations as part of each proof.

## Build

With [elan](https://lean-lang.org/install/) installed, run

```sh
lake exe cache get
lake build
```

To check a single solid, run `lake build` with its target name, for example
`lake build SnubCube`. Each build prints the axioms of the public
`not_rupert` theorem and fails if it depends on any axiom outside
`propext`, `Classical.choice` and `Quot.sound`.

## Compile times and tree sizes

| Solid | Compile time | Global nodes | Global leaves | Max depth | Local checks | Tree bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Rhombicosidodecahedron | 1 min 22 s | 39,602 | 19,804 | 46 | 7,936 leaves | 146,479 |
| Deltoidal hexecontahedron | 2 min 9 s | 48,384 | 24,195 | 50 | 6,825 leaves | 173,252 |
| Snub cube | 48 s | 25,388 | 12,697 | 36 | 39 blocks | 765,827 |
| Snub dodecahedron | 59 s | 41,564 | 20,785 | 37 | None | 1,422,161 |
| Pentagonal hexecontahedron | 1 min 39 s | 62,496 | 31,251 | 28 | None | 2,176,160 |

Each solid has six global binary trees. Nodes include splits and leaves.
Depth counts splits from a root. Local checks are counted once even when
several global leaves invoke them. The RID count includes 313 corner leaves
and 7,623 other local leaves. The snub cube uses a separate cover of 39
blocks for the exact contacts. The two remaining proofs cover all cases
in their global trees.

**Tree bytes** counts the uncompressed UTF-8 contents of all global and
local tree strings, including spaces, batch references and batch data.
It excludes surrounding Lean code, separate contact tables and the snub
cube's 39 blocks. The RID and deltoidal proofs reconstruct supporting
normals from vertex indices. The other three store numeric witnesses
directly in the trees, which takes more bytes per leaf.
Run [`python3 scripts/tree_stats.py`](scripts/tree_stats.py) to reproduce
the counts from the Lean sources.

Times are wall-clock measurements rounded to the nearest second, using
Lean 4.37.1 and cached Mathlib on a Ryzen 9 5950X with 16 logical CPUs
available. The shared library, including the packed checker, took
35 s to build. The table excludes that time. The pentagonal
hexecontahedron reuses the snub dodecahedron geometry built in the
preceding step.

To reproduce the measurements, start with a fresh project build directory
and run the targets in order.

```sh
lake exe cache get
time lake build Nopert
time lake build DeltoidalHexecontahedron
time lake build Rhombicosidodecahedron
time lake build SnubCube
time lake build SnubDodecahedron
time lake build PentagonalHexecontahedron
```

## Use the results

```lean
import NopertsRoundup

#check (Rhombicosidodecahedron.not_rupert : ¬ IsRupert Rhombicosidodecahedron.vertices)
#check (DeltoidalHexecontahedron.not_rupert : ¬ IsRupert DeltoidalHexecontahedron.vertices)
#check (SnubCube.not_rupert : ¬ IsRupert SnubCube.vertices)
#check (SnubDodecahedron.not_rupert : ¬ IsRupert SnubDodecahedron.vertices)
#check (PentagonalHexecontahedron.not_rupert : ¬ IsRupert PentagonalHexecontahedron.vertices)
```

Each solid also exports `card_vertices`. Import the individual module to use
just one result. For a new proof, `import Nopert` brings in `IsRupert`,
the Euclidean space notation and the axiom check.

## Finding and reusing proofs

`lake build Nopert` builds the shared library. Import the modules you
need from [Geometry](Nopert/Geometry) for the Rupert property and Euclidean
geometry, or [Cayley](Nopert/Cayley) for rotation coordinates and polynomial
bounds.

For a solid with icosahedral symmetry, start with [Icosahedral](Nopert/Icosahedral).

- [Rotations](Nopert/Icosahedral/Rotations.lean) defines the 60 rotations.
  Prove that they preserve your vertex set. Then
  [ChamberOrbit](Nopert/Icosahedral/ChamberOrbit.lean) puts a viewing direction
  in a fundamental chamber and [Reduction](Nopert/Icosahedral/Reduction.lean)
  bounds the Cayley coordinates of a maximal-trace rotation.
- [Separation](Nopert/Icosahedral/Separation) gives bounds for separating
  projections using supporting normals. [Contact](Nopert/Icosahedral/Contact)
  supplies interval arithmetic and local coordinate frames for poses
  near contact.

Each solid has its own directory with a `Certificates/` subdirectory for
the plans, batches and their checks. The [RID](Rhombicosidodecahedron)
and [deltoidal](DeltoidalHexecontahedron) proofs use the Lean namespaces
`Icosahedral.RID` and `Icosahedral.DH`. To follow either proof back to the
checks, start with [RID](Rhombicosidodecahedron/Certificates/Main.lean)
or [deltoidal](DeltoidalHexecontahedron/Certificates/Main.lean) certificate assembly.

The snub cube, snub dodecahedron and pentagonal hexecontahedron share
[Chiral](Nopert/Chiral). The `Chiral` namespace contains the polynomial
[expressions](Nopert/Chiral/Expressions.lean), [sign test](Nopert/Chiral/Kron.lean)
and [box subdivision](Nopert/Chiral/Boxes.lean). `Chiral.Packed` adds
[support checks](Nopert/Chiral/Check.lean) for approximate vertex coordinates.
[Icosahedral/Chiral](Nopert/Icosahedral/Chiral) specializes the search region
and tree checker to icosahedral symmetry. The [snub cube](SnubCube) has
its own search region and a [three-model check](SnubCube/Check.lean)
for close comparisons.

After `lake build`, run [`lake env lean scripts/check_imports.lean`](scripts/check_imports.lean)
to check that the shared library imports no solid modules. The only import
between solid proofs is the pentagonal hexecontahedron's use of the
[snub dodecahedron geometry](SnubDodecahedron/Geometry.lean) to define
its polar dual.

## License and provenance

Licensed under the [Apache License, Version 2.0](LICENSE).

The RID and deltoidal proof sources and accompanying notes come from
[Noperthedron](https://github.com/jcreedcmu/Noperthedron), branch
`research/deltoidal-hexecontahedron`, commit
`12384b0c41342c2c322d84aaa14c6af37a7759ac`. This project separates the
shared icosahedral geometry from the two proofs, parallelizes the RID
contact checks and adapts the notes to the new layout.

The [snub cube notes](docs/snub-cube.md#checking-and-provenance) describe
the proof and its use of code from NopertTriakisTetrahedron and Noperthedron.
The [icosahedral proof notes](docs/chiral-icosahedral.md#sources) link the
sources for the snub dodecahedron and pentagonal hexecontahedron coordinates.

Upstream credits include [NopertTriakisTetrahedron](https://github.com/dwrensha/NopertTriakisTetrahedron)
for the Cayley matrix code and
[badly-drawn-wizards/noperthedron](https://github.com/badly-drawn-wizards/noperthedron)
© 2025 Reuben Steenekamp. Both are licensed under Apache 2.0.
