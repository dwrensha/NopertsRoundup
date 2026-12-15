# Noperts Roundup

Lean 4 proofs that specific convex polyhedra lack the
[Rupert property](Noperthedron/MainTheorem.lean). For each solid, the theorem
rules out any two rotations and planar translation that put one projection
strictly inside the other.

| Solid | Lake target and Lean import | Vertices | Proof |
| --- | --- | ---: | --- |
| Rhombicosidodecahedron (RID) | [`Rhombicosidodecahedron`](Rhombicosidodecahedron.lean) | [60](SmallerNopert/RID/Standard.lean) | [Proof notes](docs/rhombicosidodecahedron.md) |
| Deltoidal hexecontahedron | [`DeltoidalHexecontahedron`](DeltoidalHexecontahedron.lean) | [62](Deltoidal/Standard.lean) | [Proof notes](docs/deltoidal-hexecontahedron.md) |

The snub cube, snub dodecahedron and pentagonal hexecontahedron are planned
additions.

## Build

With [elan](https://lean-lang.org/install/) installed, run

```sh
lake exe cache get
lake build
```

To check one proof, use `lake build Rhombicosidodecahedron` or
`lake build DeltoidalHexecontahedron`. Both targets include their certificate
plans in the Lean sources. The kernel checks the reconstructed proofs.
Each target prints the original theorem's axioms and fails if the public
`not_rupert` theorem depends on any axiom outside `propext`, `Classical.choice`
and `Quot.sound`.

## Use the results

```lean
import NopertsRoundup

#check (Rhombicosidodecahedron.not_rupert : ¬ IsRupert Rhombicosidodecahedron.vertices)
#check (DeltoidalHexecontahedron.not_rupert : ¬ IsRupert DeltoidalHexecontahedron.vertices)
```

Each solid also exports `card_vertices`. Import the individual module to use
just one result. For a new proof, `import Nopert` brings in `IsRupert`,
the Euclidean space notation and the axiom check.

## Shared code

`lake build Nopert` builds the supporting library without either final
certificate check. The original module names are preserved.

- [Noperthedron](Noperthedron) defines the Rupert property and basic geometry.
- [Cayley](Cayley) provides rotation coordinates and polynomial bounds.
- [SmallerNopert](SmallerNopert) contains the icosahedral symmetries,
  separation tests and RID geometry. The deltoidal proof reuses several
  RID lemmas and its chart decoder.

## License and provenance

Licensed under the [Apache License, Version 2.0](LICENSE).

The proof sources and accompanying notes come from
[Noperthedron](https://github.com/jcreedcmu/Noperthedron), branch
`research/deltoidal-hexecontahedron`, commit
`12384b0c41342c2c322d84aaa14c6af37a7759ac`. The imported Lean files are
unchanged. The notes have been adapted to this project's layout.

Upstream credits include [NopertTriakisTetrahedron](https://github.com/dwrensha/NopertTriakisTetrahedron)
for the Cayley matrix code and
[badly-drawn-wizards/noperthedron](https://github.com/badly-drawn-wizards/noperthedron)
© 2025 Reuben Steenekamp. Both are licensed under Apache 2.0.
