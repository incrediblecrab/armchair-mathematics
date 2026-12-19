REPORT: **There is no counterexample at \((9,3)\).** The exhaustive search gives \(R_{\mathrm{ref}}(P_9^{\mathrm{alt}},C_3^{\mathrm{mon}})\le 20\). Together with Table 8’s lower bound, this gives **exactly 20**, as conjectured. It does not settle other parameters.

**Graph classification.** The numbers of nonisomorphic maximal triangle-free blue graphs surviving at **78, 79, and 80 edges were respectively 0, 0, and 1**. The sole graph is the balanced \(C_5\) blow-up with four vertices per class. Its order search was **UNSAT**: the clauses from three-class projections alone closed it.

The classification covers every potential avoider. An edge surviving seven alternating extreme-neighbor deletions extends outward through the seven rounds to a red reflective \(P_9\). The rounds therefore remove all red edges, at most \(19+18+\cdots+13=112\), leaving at least 78 blue. Saturating blue preserves avoidance. Blue independence number and maximum degree are both at most eight, so the total degree deficit from eight is at most four. Among the at least 16 degree-eight vertices, two must be adjacent; their neighborhoods are disjoint independent eight-sets. The enumeration covered all seven triangle-free graphs on the remaining four vertices up to isomorphism, and all admissible mask multiplicities on both sides. Maximality forces a cross-edge exactly when its masks are disjoint.

**Independent order certificate.** Number the five classes cyclically so equal or consecutive classes give red edges. On three consecutive classes labeled \(0,1,2\), I checked all 220 nine-subsets of each of the 34,650 words with four copies of each label, using rank order \(081726354\) and its reflection. Exactly **476** words avoided both paths. Let \(F\) list classes by first occurrence, earliest first, and \(L\) by last occurrence, latest first. Up to exchanging 0 and 2, the complete list from those 476 words was
\[
012:\ L\in\{201,210\},\qquad
021:\ L=210,\qquad
102:\ L\in\{102,120\}.
\]

Rotate a putative global order so class 0 starts first. On \((4,0,1)\), the middle class starts first, so it ends last; the global last class cannot be 4 or 1. On \((0,1,2)\), endpoint 0 starts first, so endpoint 2 ends last; the global last class cannot be 0 either. By reflection take the global last class to be 2. On \((1,2,3)\), middle class 2 ends last, so it starts first. Thus \((0,1,2)\) has \(F=021\), forcing \(L=210\): **the last 1 is after the last 0**, contradicting the projection onto \((4,0,1)\). This excludes arbitrary interleavings, not just contiguous class orders.
