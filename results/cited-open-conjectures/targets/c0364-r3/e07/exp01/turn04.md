REPORT:

No counterexample occurs in the specified rank-nine search. Of the \(24\cdot4^7=393{,}216\) block-order and gap choices, 37,083 gave a nonnegative integral \(\nu_9\). Exact hive enumeration found 2,342 triples with \(C(1)=3\). **None had hive dimension three; every one satisfies the conjecture for all stretches.**

| Rational hive polytope | Triples | Exact \(C(2)\) | \(C(M)\) for every \(M\ge1\) |
|---|---:|---:|---|
| Lattice-length-two segment | 126 | 5 | \(2M+1\) |
| Unimodular triangle | 2,216 | 6 | \(\binom{M+2}{2}\) |

The all-stretch conclusion does not rely on extrapolating from \(C(2)\). For each triple, I retained its three integral hives and checked their LR tableaux. At their centroid, let \(B\) be the matrix of tight rhombus inequalities on the 28 interior coordinates, oriented so feasible displacements satisfy \(Bd\ge0\). Across 300 distinct tight patterns, exact integer checks gave \(y\ge0\) with \(B^\mathsf{T}y=0\). The rows with \(y_i>0\) therefore force equalities throughout the polytope. Their rational rank was 27 or 26, and the three hives attained the resulting dimension bound. A supporting rhombus was checked at **each** endpoint or triangle edge, proving the polytope was exactly their convex hull. With only three lattice points, the segment has lattice length two, and the triangle is unimodular by Pick’s theorem.

For an explicit quadratic case, take \(\lambda=(2,2,2,1,1,1)\), \(\mu=(3,3,2,2,2)\), and \(\nu=(4,4,3,3,2,2,1,1,1)\). Its exhaustive base tableaux, with rows separated by `/`, are `11/22/3/34/4/5/1/2/5`, `11/22/3/14/3/5/2/4/5`, and `11/22/3/14/2/5/3/4/5`. The smallest linear case had \(\lambda=(6,6,6,2,2,2)\), \(\mu=(6,6,2,2,2)\), and \(\nu=(8,8,6,6,4,4,2,2,2)\).

The potential cubic dimension from the flag count was never realized at base coefficient three in this family with gaps \(1\) through \(4\). This rules out the bounded hypothesis, not a counterexample at larger gaps or for other block types.
