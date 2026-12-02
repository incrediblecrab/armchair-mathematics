REPORT:

**No counterexample.** The distinguished-basis gamma quartics share three strict separators across **all \(4^{12}=16{,}777{,}216\)** affine-line multiplicity patterns, including every unequal weighting of intersecting lines. The stronger local hypothesis holds for this entire finite test.

For each pattern I solved \((uA)h=(uB)_{\bullet,D}\) on the subsets of the nine identity columns \(D\), with \(A_e=(-1)^e(1+x+\cdots+x^e)\), \(B_e=(-x)^e\), and entrywise weights \(u(I,J)\). I extracted \(G_D\) from \(h(\varnothing)=(1+x)^8G_D(x/(1+x)^2)\). The affine group of order 432 reduced the exhaustive computation to 46,116 orbits; an independent Burnside count gave the same total.

Rational root isolation identified the separators. Exact integer evaluations then verified them on every orbit. All five coefficients were positive, and the minimum signed margins were:

| Separator \(q\) | Required sign \(\sigma\) | Minimum of \(\sigma G_D(q)/G_D(-q)\) |
|---|---:|---:|
| \(-3\) | \(-\) | \(180329/1675051\) |
| \(-1/4\) | \(+\) | \(3326430701745295298607145386820309/49008584912897499266871546610062339\) |
| \(-1/22\) | \(-\) | \(4702/371223\) |

Thus every tested quartic has exactly one simple root in each interval cut out by \(-\infty,-3,-1/4,-1/22,0\). The same holds for any nonzero nonnegative combination of these quartics.

**Full-polynomial checks.** Summing contributions over all bases agreed with independent Möbius and dual-kernel inversion on two generic support matrices. With column supports encoded as binary row masks, \((1,2,4,7)\) gave \(H^*\) coefficients \((3,11,3)\) from 4 bases; \((1,2,4,8,16,7,7,28)\) gave \((18,326,757,326,18)\) from 36 bases. Coefficients are in ascending order.

The separators also certify the **full rank-nine polynomial** when all nonzero multiplicities lie in one parallel class: the matroid is \(\bigoplus_{i=1}^3 U_{3,3+m_i}\), so every basis has the same local quartic up to relabeling. For intersecting support lines, other bases need not have the tested closure-size function. There the exhaustive result certifies the distinguished basis only: it supports the separator approach but does not settle Conjecture 7.3.
