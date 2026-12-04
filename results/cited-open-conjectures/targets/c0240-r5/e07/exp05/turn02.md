REPORT:
**No counterexample.** None of the 6,299,748 labelled split configurations even tied its star. The unsplit baselines reproduced both ties exactly: \(2^{31}\) for the four-point target and \(1{,}024\) for the ten-hole target.

| Points moved | Largest split family, four-point target | Largest split family, ten-hole target |
|---:|---:|---:|
| 0 | 1,439,694,848 | 643 |
| 1 | 301,989,888 | 132 |
| 2 | 1,439,694,848 | 643 |

For each target and unordered pair \(u,v\), the count came from inverting the 512 translate-containment counts and summing the exact traces accepted by the split-line rule. The four-point maximum is attained at \(B_0\) with \(u=(0,1),v=(0,2)\): the accepted counts with neither extra shift, only \(u\), only \(v\), and both are respectively \(1{,}179{,}648{,}000,\ 125{,}829{,}120,\ 125{,}829{,}120,\ 8{,}388{,}608\). At \(D_0\), the pair \(u=(0,1),v=(0,4)\) gives \(628+7+7+1=643\).

The apparent recovery after two moves comes entirely from horizontal translations of the original targets: the six nonzero translations account for all \(6\cdot294=1{,}764\) four-point maximizers and all \(6\cdot168=1{,}008\) ten-hole maximizers. **The proposed split is ruled out through two moves; this does not settle the general conjecture.**
