REPORT:

No counterexample. All **414** prescribed pentagon replacements on the six tight 16-vertex cores admit eight independent sets covering every vertex exactly three times. Choosing one uniformly certifies \(\chi_f\le 8/3\) directly. The hypothesis is exhausted for these cores; the computation does not settle the general conjecture.

Counts below are labeled placements modulo pentagon symmetry. The path orders range over all plane embeddings of the original core. Each \(\chi_f\) optimum was certified by a rational independent-set cover and matching integer vertex weights.

| Replacement | Placements | Nonisomorphic graphs | Min. deficit \(0\) | Min. deficit \(1/8\) | \(\chi_f=5/2\) | \(\chi_f=18/7\) | \(\chi_f=13/5\) | \(\chi_f=8/3\) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Cubic vertex | 228 | 60 | 228 | 0 | 126 | 0 | 36 | 66 |
| Cubic path, exposed face order | 186 | 40 | 182 | 4 | 106 | 20 | 24 | 36 |

The four placements attaining the deficit threshold give only **two** nonisomorphic graphs. Both consist of a tight 16-vertex subgraph \(Q\) containing the pentagon, plus a path \(u-x-y-v\) parallel to an existing edge \(uv\) of \(Q\). This explains why the threshold is sharp but not an obstruction. Since \(\alpha(Q)=6\), every host set \(I\) satisfies
\[
|I\cap(V(Q)\setminus V(C_5))|+\alpha(C_5[A(I)])\le 6.
\]
At host marginals \(3/8\), the eleven vertices of \(Q\) outside the pentagon force expected deficit at least \(2+11(3/8)-6=1/8\). Yet any coloring of \(Q\) extends: give \(x\) the colors of \(v\), and \(y\) the colors of \(u\).

**Rebuildable threshold example.** Start with graph6 ``OhcGGc@?G?_@?`?C__K@@``, delete the path \((0,4,3)\), add the cyclic pentagon \((16,17,18,19,20)\), and attach its vertices respectively to \((1,2,7,5,15)\). In increasing order of surviving and new vertex labels, the color masks are
`[100,11,161,70,56,7,56,67,164,25,194,28,224,152,100,131,88,7]`.
Each mask has three bits; adjacent masks are disjoint. The eight host deficits are \(0,0,0,0,0,1,0,0\), attaining \(1/8\) exactly. Unit weights except zero on vertices \(1,2\) give \(w(V)=16\) and \(\alpha_w=6\): **equality**, not the strict inequality needed for a counterexample.

Allowing every path matching that is planar *after* deletion enlarged the path search from 186 to 362 placements. All 362 still admitted an \((8:3)\)-coloring; the 24 threshold placements yielded the same two graphs.
