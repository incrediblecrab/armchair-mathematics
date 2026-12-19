REPORT:

**Eight of the 30 tested sextuple classes admit an all-height exclusion using only the two disks at infinity.** They exclude **26,266 distinct masks out of 94,382** in the reconstructed length-57 pool, leaving 68,116. The original 46,812 masks were not supplied, so their exact overlap is unknown. **No counterexample to \(Q(N)=Q(N;24,1)\) was found.**

The trials were ranked by distinct uncovered masks per rational isomorphism class in the reconstructed pool. In the table, \((u,v)\) are the coefficients modulo \(343\) of a primitive annihilator \((u+vx)\,dx/y\). The last column counts only previously uncovered masks; none of the other 22 trials was counted as an exclusion.

| Six hit indices \(S\) | 2-descent columns / independent constraints | \((u,v)\bmod343\) | Newly excluded masks |
|---|---:|---:|---:|
| \(0,1,2,31,53,55\) | 40 / 35 | (25, 242) | 8,176 |
| \(0,1,11,12,23,24\) | 28 / 23 | (103, 318) | 3,616 |
| \(0,2,24,26,53,55\) | 40 / 35 | (257, 232) | 3,398 |
| \(0,3,22,25,51,54\) | 36 / 31 | (169, 113) | 2,508 |
| \(0,1,3,13,53,54\) | 32 / 27 | (58, 320) | 2,372 |
| \(0,1,23,41,52,54\) | 48 / 43 | (333, 88) | 2,268 |
| \(0,1,2,12,53,55\) | 40 / 35 | (233, 111) | 1,984 |
| \(0,1,11,30,41,52\) | 40 / 35 | (28, 34) | 1,944 |

**Arithmetic certificate.** For \(C_S:y^2=\prod_{i\in S}(x+i)\), put \(L=\prod_{0\ne i\in S}i\). The split odd model has roots \(e_i=-L/i\). On each curve, imposing local Kummer-image membership directly gives dimension \(5\) for the global descent space. The rational Weierstrass classes span four dimensions, and the class of \((0,L^2)\) adds a fifth. Thus each Jacobian has rank **exactly one**.

For the first row, the odd-model roots are \((-180730,-90365,-5830,-3410,-3286)\). At \(\infty,2,3,5,11,13,17,29,31,53\), the cumulative constraint ranks are \(2,8,12,16,20,24,28,32,35,35\). To reproduce the differential, set \(D=\infty_--\infty_+\) and \(h=x^3+71x^2+(1641x-7079)/2\). Then
\[
4\bigl(\textstyle\prod_{i\in S}(x+i)-h^2\bigr)
=452039x^2+23956198x-50112241.
\]
The two residual points with \(y=h\), minus \(2\infty_+\), represent \(3D\). Tracing their integrals of \(dx/y,x\,dx/y\) in \(t=1/x\) gives \((A,B)=(707,175)\bmod 2401\). Hence the exact annihilator defined by \((B,-A)/7\) reduces to \((25,242)\bmod343\).

**Why this excludes six squares.** For every row, the six indices are distinct modulo 7. If \(x=a/q\) were 7-integral, at least five distinct nonzero residues \(x+i\) would have to share one quadratic character because \(q(x+i)\) are squares. Each character class has only three residues. The resulting rational point must therefore lie in an infinity disk. In either disk \(dx/y\) vanishes at infinity and \(x\,dx/y\) does not. Every tabulated \(v\) is a 7-adic unit, so the annihilating integral has just its known zero, infinity itself, in that disk. No finite progression realizes the sextuple.

The eight rows give **124 distinct placements** under translation, reflection and index dilation in \([0,56]\). A historical mask is excluded by these certificates exactly when it contains one of those placements. If the historical pool was obtained from the reconstructed placed, oriented pool solely by the 21 earlier short five-class filters, an integer-weight coverage bound guarantees **at least 3,989** newly excluded historical masks regardless of which 21 filters were used. That is a conditional lower bound, not an exact historical count.
