REPORT:

**No counterexample: every set in the proposed conic-ray packet family determines at least \(p+2\) directions.** This rules out the hypothesis for all admissible primes, labels, and cosets, including even \(k\). It does not settle the conjecture for arbitrary nonplanar sets.

The certificate needs only \(k\) chords. On chord \(ij\), the mixed directions are exactly \([v_i-rv_j]\) for \(r\in(c_j/c_i)H\). These are \(h\) distinct directions, none a ray direction. Take the \(k-1\) chords through vertex \(0\): their mixed-direction sets are disjoint, since the chords meet only at \([v_0]\). Now add chord \(12\). It contributes no duplicate on chords \(01\) or \(02\), which it meets only at an endpoint, and at most one duplicate on each of the other \(k-3\) chords. Including the \(k\) ray directions gives
\[
D\ \ge\ k+(k-1)h+h-(k-3)=kh+3=p+2.
\]

The exact chord-intersection search, exhaustive over labels and cosets up to affine label changes and common dilation, gave:

| \(k\) | Primes \(p\), in order | Exact minimum \(D\), in order |
|---|---|---|
| 3 | 7, 13, 19 | 9, 15, 21 |
| 4 | 5, 13, 17, 29, 37, 41 | 8, 20, 25, 44, 56, 61 |
| 6 | 7, 13, 19, 31 | 12, 25, 40, 66 |

Direct enumeration of normalized point differences confirmed each minimum witness. The bound is **sharp within the family**: for \(k=3\) the selected chords are all the chords, with no mixed-direction overlap. For example, over \(\mathbb F_7\) take \(S=\{0\}\cup\{\pm(1,u,u^2):u\in\{0,1,6\}\}\). The three positive representatives have determinant \(2\bmod 7\), certifying nonplanarity. Its 21 unordered point pairs give six directions twice each and three directions three times each: exactly \(9=p+2\).
