REPORT:

**No counterexample found.** Using the reductions in the research log, the exact screens exclude every cycle rank \(55\le k\le256\). A separate certificate excludes maximum degree \(\Delta\le160\) at **any** cycle rank. Combined with the earlier exclusions, a counterexample must therefore satisfy **both** \(k\ge257\) and \(\Delta\ge161\). The evidence favors \(R\ge\mathrm{rad}-1\), but does not prove it in general.

| Cycle rank | Positive mixed-screen profiles | Graphical direct degrees | Certified by the original star bound | Certified by the direct defect bound |
|---:|---:|---:|---:|---:|
| 55 | 133 | 110 | 110 | 110 |
| 56 | 3,673 | 3,428 | 3,240 | 3,428 |

Here the direct-edge cost \(W\) was minimized exactly. The **single star alone** already misses 188 graphical profiles at rank 56; using the same \(W\) in the defect bound closes all of them. At higher ranks, direct-forest radius bounds and rational lower bounds on \(W\) certified whole groups of profiles without requiring individual minimizers. For \(\Delta\le160\), the rank-independent check covered 327,590,406 direct endpoint-type pairs and 316 endpoint types with no direct edge. The largest local charge was \(-8971174689/50000000000000\); all were nonpositive after integer verification.

**Explicit check on a rank-71 minimizer.** On vertices \(0,\ldots,59\), for each \(j=0,\ldots,117\), join \(12+(j\bmod46)\) to \(\lfloor j/10\rfloor\) if \(j<100\), and to \(10+\lfloor(j-100)/9\rfloor\) otherwise. Add the ten edges \((38,39),(40,41),\ldots,(56,57)\) and the two edges \((10,58),(11,59)\). This connected graph realizes minimum \(W\) for the weakest profile in the final rank-71 bucket. Exact distances give 48 vertices of eccentricity 8 and 12 of eccentricity 9, so \(\mathrm{rad}=8\). Its edge-degree pairs give
\[
R=\frac{118}{\sqrt{30}}+\frac{10}{3}+\frac{2}{\sqrt{10}}>7=\mathrm{rad}-1.
\]
Thus even this relaxation survivor, realized at minimum direct-edge cost, is not a counterexample.
