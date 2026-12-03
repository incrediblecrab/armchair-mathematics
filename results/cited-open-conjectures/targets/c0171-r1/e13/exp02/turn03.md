REPORT: No Whitney flip in the tested family crosses \(R\). Across all **137,595,497,991** unordered pairs of eligible marked constructions, **9,795,072,903** flips changed the radius, some by as much as three. Every higher-radius gluing still satisfied \(R>\mathrm{rad}\).

| Absolute radius change | Construction pairs | Certified lower bound on \(R-\max(r_{\rm straight},r_{\rm crossed})\) |
|---:|---:|---:|
| 0 | 127,800,425,088 | 0.898979485556 |
| 1 | 9,762,529,243 | 1.174085816269 |
| 2 | 32,169,797 | 1.745877336970 |
| 3 | 373,863 | 2.692130429894 |

The search covered all 524,586 eligible markings of connected cyclic atlas cores on 4–7 vertices, with no subdivision or with 2, 5, or 8 vertices inserted into one edge. Partners could have different terminal degrees and distances. The table entries are **exact rational lower bounds**, not floating-point estimates: each edge weight \(1/\sqrt{d_ud_v}\) was rounded *down* to a multiple of \(10^{-12}\). Pairs count constructions, not isomorphism classes.

**Explicit near miss.** Take pieces \(A\) and \(B\) sharing only terminals \(0,1\), with edges
\[
E_A=\{24,04,34,05,15,13\},\qquad E_B=\{16,07,08,78,18\},
\]
where \(uv\) denotes the edge \(\{u,v\}\). In vertex order \(0,\ldots,8\), the straight union has BFS eccentricities \((3,3,4,3,3,3,4,3,3)\). Swapping \(0,1\) in \(B\) alone gives \((2,3,4,3,3,3,3,4,3)\). The radii are therefore **3 and 2**. Both gluings have edge-degree types \((1,3),(1,4),(2,3),(2,4),(3,4)\) with counts \(1,1,2,4,3\), respectively, giving
\[
R=\frac12+\frac{\sqrt6}{3}+\sqrt2+\frac{5\sqrt3}{6}>3.
\]

The radius-jump mechanism is real, but the crossing hypothesis is ruled out for this finite family. The evidence favors the paper’s inequality without settling it for arbitrary graphs.
