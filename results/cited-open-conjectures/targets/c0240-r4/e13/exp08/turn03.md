REPORT:

No counterexample: for both Singer lines and **every one-point switch tested**, the maximum density is exactly \(2^{-|B|}\), with no restriction on the family \(\mathcal F\).

| \(q\) | Group | Labelled patterns, including the line | Affine classes | Exact maximum \(\lvert\mathcal F\rvert\) | Density |
|---|---|---:|---:|---:|---:|
| 4 | \(\mathbb Z/21\) | 81 | 17 | 65,536 | \(1/32\) |
| 5 | \(\mathbb Z/31\) | 151 | 51 | 33,554,432 | \(1/64\) |

The certificate uses \(M(S)=\{t:B+t\subseteq S\}\). Two sets are compatible exactly when their masks meet. If \(P\) is a member’s mask of minimum size \(m\), the entire family lies in the pool of sets \(S\) with \(|M(S)|\ge m\) and \(M(S)\cap P\ne\varnothing\). Mask weights came from the exact histogram of supersets of \(B\); rotating a mask preserves its weight, rather than adding another copy of that weight.

**At \(q=4\)**, the screen covered 11,458 anchor orbits with \(m\ge3\). Every pool with \(m\ge4\) had size at most 48,860. Exactly 60 triple-anchor orbits exceeded 65,536 on the first pass. The largest pool was 74,732, for \(B=(L\setminus\{1\})\cup\{2\}\) and \(P=\{0,3,6\}\). But a winning family cannot contain *any* triple mask whose own pool is too small. Deleting those masks reduced even the largest of the 60 surviving pools to **44,504**. No matching or branching was needed.

**At \(q=5\)**, no anchor survived the first pass. The largest exact triple-anchor pool was **28,049,494**, for switch \(a=0,b=23\) and \(P=\{0,18,30\}\). The proposed switch \(a=0,b=10\) peaked at **27,187,558**, with the same anchor. For \(m\ge4\), summing the eligible star counts over the \(m\) anchor bits gave an upper bound of **19,659,172** across all classes.

For completeness, \(m=1\) forces a fixed translate. For \(m=2\), let the anchor’s two translates be \(A,A'\). Every member contains at least one. Pair the sets containing only \(A\) bijectively with those containing only \(A'\): swap \(A\setminus A'\) with \(A'\setminus A\) by a fixed bijection and complement all coordinates outside \(A\cup A'\). Each paired intersection lies inside the anchor but contains neither translate, so at most one set per pair can be chosen. Including the sets containing both gives at most one star’s size. The star \(\{S:B\subseteq S\}\) attains that bound in every case.

Thus this hypothesis is ruled out for \(q=4,5\); the computation does not settle the conjecture for other \(B\).
