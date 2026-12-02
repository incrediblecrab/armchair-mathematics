REPORT:
No counterexample was found at \(n=59\). All 196 occupied ten-bit rank bins passed every proposed obstruction test. At all 195 joins between occupied bins, the consecutive first-occurrence words had displayed Hamming distance exactly one, so those joins are certified edges of \(Q_{59}\).

The bins contained exactly \((2^{59}-2)/59=9{,}770{,}521{,}225{,}481{,}754\) nonconstant necklaces. I computed bin counts by differencing cyclic threshold traces after removing constants and dividing by 59. Count bisection gave the actual endpoint ranks; each endpoint was checked against all 59 rotations.

| Within-bin test | Exact result |
|---|---|
| Weight crossings | No negative crossing or zero separating occupied weights. The minimum internal crossing was 1, at weight cut \(1\mid2\) in bin 0. |
| Weight/run incidence flow | All 196 flows saturated both sides with the actual endpoint demands. Total flow was \(9{,}770{,}521{,}225{,}481{,}558\), exactly the number of within-bin steps. |
| Two-one heights, \(s=1,2,4\) | All 6,774, 6,778 and 6,788 internal height cuts passed, respectively. For each separation, exactly one cut required only one crossing: \(55\mid56\) in bin 341. |

The ten-bit obstruction search is **exhausted without a failure**: no bin was flagged for descent. The 195 joins support the stronger displayed-word conjecture directly; inside the bins, the tests establish only necessary conditions, not adjacency.
