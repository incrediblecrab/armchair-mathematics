REPORT:
**Exactly 32 twelve-gap and 60 thirteen-gap support orbits reduce to rank seven before the prior SAT exclusions.** All 92 reduce in one rectangular complement, after simultaneous duality if needed. Closing under rank-eight complements adds **zero**. No KTT counterexample was found.

| Positive gaps | Full \(s=9\) orbits | Trailing block lengths in the reducing orientation | Number among the stated unresolved orbits |
|---|---:|---|---:|
| 12 | 4,601 | \((3,3,3)\): 32 | 0–32 of 3,564 |
| 13 | 3,079 | \((2,3,4)\): 57; \((3,3,3)\): 3 | 0–60 of 2,655 |

The last column cannot be narrowed from the supplied data: the log gives the sizes of the SAT-excluded sets, not their orbit identifiers. Both zero overlap and complete overlap with the SAT exclusions are consistent with those sizes. Thus the reduction works at all widths on the identified strict families, but whether it covers **previously unresolved** families is undetermined.

**Replay rule.** Write each normalized rectangle factor as its composition of 8 into equal-part block lengths, highest part first. Enumerate unordered triples of compositions with \(g+3\) blocks altogether and \(\sum_B\binom{|B|}{2}=12\), identifying simultaneous reversal. If the three trailing lengths sum to 9, apply the complement \(C\); if the three leading lengths sum to 9, apply duality then \(C\). These are exactly the reducing sequences. Each of the 92 supports admits a strict witness: assigning each positive gap the sum of its adjacent block lengths gave minimum slack at least 2 over all 8,499 proper coefficient-one Horn inequalities.

To replay \(C\) on **actual gaps**, let \(Z\) be the trailing-length sum and \(r=16-Z\). A side with blocks \((b_1,\ldots,b_m,z)\), positive gaps \((d_1,\ldots,d_m)\), and width \(w=\sum d_i\) becomes
\[
(b_m,\ldots,b_1,z+r-8),\qquad (d_{m-1},\ldots,d_1,t-w).
\]
If \(t=w\), the last gap vanishes and \(b_1\) merges with the zero block. This case is absent on the strict starts: \(t-w\) is a proper Horn slack in either orientation. After a neutral complement the new width is \(t-d_m<t\). Such a move keeps \(Z=8\); the leading and trailing sums together are at most \(27-g<16\), so the opposite orientation cannot drop rank. Repeating \(C\) just undoes it.

As an exact LR control, \(\lambda=\mu=(7,6,5,3,3)\), \(\nu=(9,9,9,6,6,4,3,2)\) reduces to \(\lambda'=\mu'=(6,6,4,3,2)\), \(\nu'=(9,9,7,6,5,3,3)\). Tableau counts on both sides were \(114\) at \(M=1\) and \(3378\) at \(M=2\). The branching-complement identity commutes with every dilation, so the **rank reduction is exact**; excluding a base-three KTT exception using that reduction still depends on the reported lower-rank exhaustion.
