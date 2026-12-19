REPORT:

**No counterexample was found. The weighted BMY test gave no exclusion beyond elementary incidence counting** for the three 20-plane block types tested. Equal weights excluded nothing. Allowing all admissible rational weights excluded 584 profiles, but every one already fails a one-color incidence bound.

| Block sizes | After unweighted screens | BMY minimum \(<12\) | \(=12\) | \(>12\) |
|---|---:|---:|---:|---:|
| \((1,7,12)\) | 0 | 0 | 0 | 0 |
| \((1,8,11)\) | 565 | 26 | 58 | 481 |
| \((1,9,10)\) | 10,802 | 558 | 765 | 9,479 |

I minimized exactly by splitting the admissible weight polygon along the dominance boundaries and checking vertices, edge minima, and interior stationary points of each quadratic. A short certificate covers **every strict exclusion**: normalize each ray \(v\), in singleton/red/blue order, to \(3v/(v_p+a v_R+b v_B)\). For \((8,11)\), the rays \((5,0,3),(2,1,0)\) exclude respectively 24 and 2 previously unexcluded profiles. For \((9,10)\), the rays \((2,0,1),(1,0,1),(2,1,0),(0,1,1)\) give first-hit counts 62, 289, 205, and 2.

For an explicit example, take red pencil-group sizes \((6,2)\) with twelve off-pencil red pairs, and blue pencil-group sizes \((5,4,1,1)\) with off-pencil majority sizes \(4^2,3^6,2^9\) (superscripts denote multiplicities). Its exact BMY minimum is \(1413/119=12-15/119\), attained at \((60,0,27)/119\). But each blue 4-secant must meet all four blue pencil groups. Both would therefore contain the same two singleton-group points, which already determine a unique line. This pair-count argument, applied to subsets of pencil groups, excludes **582 of the 584**. In the remaining two, an exterior blue point needs eight distinct red owners for its blue secants and two further red points to be unsafe; only nine exist.

The downstream tests distinguish failure of an assignment from failure of a profile. For \((1,8,11)\), one coupled run proved 14 whole profiles owner-infeasible and rejected 432 fixed covers across 114 other profiles, allowing all sweep orders. For \((1,9,10)\), a deterministic sample of 100 gave 54 owner-infeasible profiles, 37 with a fixed cover rejected by the sweep, and 9 undecided. **A rejected cover does not exclude its other owner assignments.**

Thus the proposed weighting is ineffective as an additional filter in this range. No surviving profile supplied real coordinates, a verified nice partition, and an obstruction for every base region. The unrestricted region-poset question remains unresolved.
