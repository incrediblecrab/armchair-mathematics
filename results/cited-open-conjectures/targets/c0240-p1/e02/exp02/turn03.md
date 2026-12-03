REPORT:

No counterexample exists in the specified search family. Both members of every eligible pair have exact maximum **512**: density \(2^{-23}\) for \(n=32\) and \(2^{-26}\) for \(n=35\). This rules out the hypothesis for these parameters, not the conjecture for arbitrary \(B\).

| \(n\) | Eligible parameter triples \((a,b,c)\) | Distinct affine pairs | Affine shapes tested | Most holes surviving first pruning round | After second round |
|---:|---:|---:|---:|---:|---:|
| 32 | 1,422 | 138 | 276 | 289 | 0 |
| 35 | 1,824 | 148 | 296 | 316 | 0 |

The triple-overlap discrepancy was real: its maximum was **3**, attained by 76 affine pairs at \(n=32\) and 86 at \(n=35\). For example, take \(n=32\), \(A=\{0,1,3\}\), \(C=\{0,4,12\}\). At shifts \(s=4,t=12\), the triple intersection has size **0** for \(D_+=A+C\) and **3** for \(D_-=A-C\), despite equal pair-overlap counts at every shift.

**Exact exclusion:** For each shape, I enumerated all subsets \(H\) of each \(D+t\), deduplicated them, and weighted each placement mask \(P(H)\) by its number of distinct holes. A singleton mask forces every compatible hole into its one block, which has only 512 subsets. After dropping singleton masks, I removed each mask \(P\) for which the total weight of masks intersecting \(P\), including itself, was below 513. No clique of weight at least 513 can lose a mask in this step. Yet the *entire* surviving weight was at most 289 or 316, respectively, so no such clique exists. All 512 subsets of \(D\) are mutually compatible, attaining the bound.
