REPORT:

**No counterexample was found.** For \(n=6,12,18\), the search exhausted every core of \(n\) disjoint equal-sum pairs, without requiring progressions. Every core that lacked an \(n\)-point zero sum was equivalent to two full parallel rows, and **every** outside point \(w\) created an \(n\)-point zero sum.

Counts are for the normalized pair sum \(z=(1,0)\). This loses no possible counterexample: if \(z\in 2G\), any \(n/2\) complete pairs already sum to zero; otherwise a basis change modulo 2 followed by a translation normalizes \(z\), preserving \(n\)-point zero sums.

| \(n\) | Search scope | Zero-sum-free at length \(n\): cores of size \(2n\) | Outside extensions tested | Min–max zero-sum \(n\)-subsets per extension |
|---:|---|---:|---:|---:|
| 6 | All equal-sum pairs | 16 | 384 | 15–50 |
| 12 | All equal-sum pairs | 64 | 7,680 | 66–60,984 |
| 18 | All equal-sum pairs | 144 | 41,472 | 153–118,195,220 |
| 24 | Three progressions, arbitrary starts and steps | 256 | 135,168 | 276–281,248,448,936 |
| 30 | Three arbitrary progressions, or six full order-5 cosets | 384 | 322,560 | 435–751,920,156,592,200 |

The counts are exact. After the signed-pair test, an independent subset DP on each surviving core \(B\), up to symmetry, counted its \(k\)-element subsets of each sum \(u\). It verified \(D_n(0)=0\); the number of zero sums after adding \(w\) is then exactly \(D_{n-1}(-w)\). At \(n=36\), the narrower three-progression search with common step \((3,0)\) or \((0,3)\) also found no uncovered point in 44,064 outside extensions.

The minimum in every table row is \(\binom n2\), attained by \(B=\{0,1\}\times C_n\) and \(w=(2,0)\): a zero sum must use \(w\), exactly \(n-2\) points from column 1, and one from column 0. Each choice of the two omitted points in column 1 uniquely determines the point in column 0.

**Verdict:** the equal-sum-pair hypothesis is ruled out at \(n=6,12,18\) and looks unpromising in the larger progression families tested. The evidence supports the conjecture but does not settle it for all \(n\).
