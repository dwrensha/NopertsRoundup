# The snub cube

Run `lake build SnubCube` to check
[`SnubCube.not_rupert`](../SnubCube.lean).
The theorem rules out strict containment for every pair of rotations and
every planar translation.

## Coordinates and symmetries

Let [t](../SnubCube/Tribonacci.lean) be the unique root of
$t^3 = t^2 + t + 1$ in $[1,2]$. We use the [24 vertices](../SnubCube/Geometry.lean)
obtained by applying the rotations of the cube to $(t,1,-t^2)$.
This is the usual snub cube with coordinates scaled by $t$.
The orbit fixes one handedness. In particular, central inversion is
unavailable as a symmetry for eliminating translations.

The [reduction](../SnubCube/Reduction.lean) uses the 24 rotations twice.

1. Choose an outer view proportional to $(1,p,q)$ with $0 \le q \le p \le 1$.
   Either sign of a viewing direction gives the same projection plane.
2. Among equivalent relative rotations choose one of maximal trace.
   Comparing it with six quarter-turns bounds each coordinate of its
   Cayley vector $(x,y,z)$ in absolute value by $27/64$.

Write the Cayley vector as a nonnegative radius times a point on one of
six cube faces. The two view parameters, two face coordinates and radius
are the five coordinates of each search box. The
[coverage proof](../SnubCube/TreeSound.lean) also includes radius zero.

## Balanced directions

For any nonzero pair $(u,v)$, the vector $(-up-vq,u,v)$ lies in the
projection plane. Strict containment implies that the score of any
rotated inner vertex in this direction, plus $uA+vB$ for the translation,
is strictly below the maximum score of the outer vertices. Choose several
such inequalities with $\sum u=\sum v=0$. Adding them cancels both
translation coordinates. It suffices to prove that the sum of the inner
scores reaches or exceeds the sum of the outer maxima.

The six [global trees](../SnubCube/Plan.lean) have 37,139 leaves.

| Leaves | Check |
| ---: | --- |
| 1,363 | The view violates $q \le p$. |
| 34,937 | Balanced integer directions rule out strict containment. |
| 839 | The box lies in the shared exact-contact region. |

At fixed directions the outer support is a maximum of affine functions
of the view. Interpolation of the four corner maxima therefore gives an
upper bound on the box, even when the maximizing vertex changes. The
[checker](../SnubCube/Check.lean) clears the positive Cayley denominator
and checks the resulting polynomial by an integer
[coefficient test](../SnubCube/Kron.lean). The
[arithmetic proof](../SnubCube/Arithmetic.lean) extends that bound to
the closed box.

To handle the irrational seed, the checker uses three integer models
whose triangle contains $10^{12}(1,t,t^2)$. For any fixed choice of outer
vertices the score differences are linear in the seed. The same directions
work at all three corners, so [interpolation](../SnubCube/Leaf.lean)
gives the bound for the exact snub cube.

## Exact contacts

The difficult family in the positive $z$ chart has $x=y=q=0$ and

$$H = pt^2 - 1 - z(p+t^2) = 0.$$

Near this family, the [39 local blocks](../SnubCube/Blocks.lean) use
directions $(a+bq,c)$. We balance $a,b,c$ separately. This allows the
directions to follow the changing view while keeping the translation
sum zero. The [local cover](../SnubCube/Cover.lean) splits at changes
in the sign of $H$ and at the support transition
$p=1/t^2+2q$.

The [gap identity](../SnubCube/ContactGap.lean) factors the vanishing
terms out of each score difference before bounding it. In particular,
one region uses $zH$ and another uses $-H$. Each remaining coefficient
is affine in each chart coordinate separately. Lean checks its summed
sign at all corners and [interpolates](../SnubCube/Interpolation.lean)
to the interior. The [conclusion](../SnubCube/ContactSound.lean) needs
only a nonnegative total gap, so it includes poses right on the family.

## Checking and provenance

The 16 `Batch` modules store the global search results. The
[loader](../SnubCube/Load.lean) reconstructs subtrees and submits proofs
by reflexivity to Lean's kernel. The build needs no external solver or
floating-point computation to certify the result.

The fixed-direction checker, polynomial arithmetic, octahedral symmetries
and proof loading adapt work from
[NopertTriakisTetrahedron](https://github.com/dwrensha/NopertTriakisTetrahedron/tree/6dd5a376e89db4bfd5098c27edf226ad6be72830).
The tribonacci lemmas come from Noperthedron's
`formal-snub-cube-nonrupert` branch, commit
`79a381f26aa8668b7e42539d9886e063800fd4ec`.
Both projects use Apache 2.0.
[Tom Murphy's snub cube notes](https://github.com/tom7/noperts/blob/3a6a43eb9092b857b850feb87c90975e6111b495/snub-cube.md)
helped identify the continuous family of contacts.
