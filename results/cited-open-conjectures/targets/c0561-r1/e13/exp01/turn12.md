REPORT:

**The proposed high-\(\Delta\) section is ruled out.** Over all 16-point Sperner sections \(G\) in the seven-distinguished-point, nine-point-block model with \(h_8(G)=0\), the maximum is **\(\Delta(G)=0\)**. A counterexample at \((17,7)\) needs a section with \(\Delta\ge5\). No symmetry among the seven distinguished points, and no restriction on the number of absent rows, was needed.

On eight block points, a missing trace of size \(v\) forbids both block ranks \(v,v+1\). Complementation sends \(v\) to \(8-v\), so five cases suffice. The exact integer upper bounds were:

| Missing block-trace size \(v\), up to complement | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Certified upper bound on \(\Delta(G)\) | 0 | 0 | −46 | −3,947 | −4,880 |

The hardest case was \(v=0\). If seven block points are not shattered, three consecutive block ranks are absent, giving an already covered gap. Otherwise rank 2 occurs and the maximum block rank \(m\) is 7, 8, or 9. If every distinguished subset has an occupied row, every maximal chain must use all eight ranks \(9,8,\ldots,2\) in that order, forcing the complete rank-9 layer. If a row is absent, splitting by occupancy of the empty and full distinguished rows gives four cases per \(m\). The worst certified bounds over those four cases were **−448, −7, and −7** for \(m=7,8,9\), respectively.

For that last exclusion, the computation used 33,051 three-coordinate local tables up to relabeling, 12,870 maximal-chain patterns, and all \(65,536\) four-coordinate witness patterns. A missing trace was required to remain missing on every compatible restriction, using the exact orbit test \(A\cap I=T\) and \(v\le r\le9-j+v\). The LP supplied prices; the bounds came from integer-scaled residual maxima over the full catalogs, not from floating-point solver objectives.

The overall bound is attained: \(G=\binom{[16]}9\) has \(|G|=11,440\), \(h_7(G)=11,440\), and \(h_8(G)=0\), hence \(\Delta=10(11,440-8,008)-3(11,440)=0\). **There is no candidate counterexample from this hypothesis.** The exclusion does not cover a high-\(\Delta\) section without the nine-point block symmetry.
