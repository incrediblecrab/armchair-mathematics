REPORT:

Every \(p_{24}\)-row at \(K=4\) passes for all nonnegative powers on \((13,35,57,17,37,18)\) in the \(A_6\) seed \(T=(02,24,04,46,06,68)\), including simultaneous negative pools. Together with the logged results, any failure on this support in this direction requires **\(K\ge5\) and a negative pool**.

The exact certificate used the full determinant \(M^2-LR\). Each negative pool has deficit 1 or 2 if both endpoints are positive. I kept its small binomials intact and grouped the signed two-copy expansion by subset-union sizes and total shifts in the remaining pools. For a free pool with \(2v+\pi\) disagreements (\(\pi\in\{0,1\}\)) and shift difference \(2k+\pi\), its orientation count is \(\binom{2v+\pi}{v-k}\). Clearing a common positive factor and expanding in the \(\binom vr\) basis gave:

| Negative pools | Center slots | Slots admitting both endpoints before free-load checks | Nonzero determinant fibers | Positive basis coefficients | Negative |
|---:|---:|---:|---:|---:|---:|
| 1 | 63 | 63 | 226,337 | 1,303,354 | 0 |
| 2 | 557 | 291 | 23,836 | 34,273 | 0 |
| 3 | 555 | 0 | 0 | 0 | 0 |

Independent Ptolemy multiplication matched **24,596** coefficient entries across 11 controls, including **1,277** positive-endpoint triples. For example, \(13^2\,35\,57^2\,17\,37^4\,18\) has pools \((-2,-2,6)\) and consecutive \(p_{24}\)-coefficients \((150,3750,1550)\) centered at \((2,-5,-5,2,-2,-6)\) in seed order. Its determinant is \(13,830,000>0\).

Thus \(K=4\) is excluded, not merely unsuccessful in a bounded search. No target-rank counterexample was found; larger defects in \(A_6\) remain unresolved.
