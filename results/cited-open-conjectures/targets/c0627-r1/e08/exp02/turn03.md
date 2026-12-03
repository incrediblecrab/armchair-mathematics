REPORT:

**No counterexample.** The nine-type core forces a \(5q\)-term zero sum at both \(q=9\) and \(q=27\), for every proposed heavy twist and **arbitrary labels on the marks**. This rules out both cap patterns at \(q=27\), including the split-edge variant. It does not decide the conjecture outside this family.

The exact computations give a stronger result: **every indexed subset of at least five marks can be completed**.

| \(q\) | Sequence length | Mark counts guaranteed to complete | Certified lower bound on \(N_{5q}\) |
|---:|---:|---:|---:|
| 9 | 85 | 5–13 | 7,226,496 |
| 27 | 265 | 5–31 | 5,586,026,399,827,539,886,080 |

**Certificate.** Let \(B_m(n)\) be the minimum, over targets in \(C_m^5\), of the number of indexed \(n\)-term selections from \(m-1\) copies of each untwisted core type reaching that target. Exact binomial-weighted enumeration gave \(B_3(8),B_3(9),B_3(10)=(24,48,24)\), and \(B_9(t)>0\) for every \(32\le t\le40\), with \(B_9(36)=164,995,453,056\).

Set \(m=q/3\). Reserve two copies of each heavy type and partition its remaining copies into \(m-1\) triples. Given any \(\ell\) selected marks, choose \(u\in\{8,9,10\}\) reserved terms to cancel their sum modulo 3. Each triple of a twisted type \(v+mW\) sums to \(3v\bmod q\), so \(t\) triples can cancel the divided residual whenever \(B_m(t)>0\). The lengths \(u+3t\) cover every integer from 32 to 40 at \(q=9\), and from 104 to 130 at \(q=27\). Taking \(u+3t=5q-\ell\) proves the claimed completion ranges. Summing \(\binom{q+4}{\ell}B_3(u)B_m(t)\) over these disjoint choices of lengths gives the table’s bounds.

For the 243 specified singleton tag tables with untwisted heavies, the **exact** \(N_{45}\) ranged from **873,676,890,006,600,484** to **61,557,696,780,850,456,074**. One mark sufficed in 240 tables; two were necessary in the other three. For example, in the untagged table take marks `00111`, `01011`, four central terms, and leaf-pair counts \((8,0),(8,0),(1,6),(8,8)\) in \((e_j,e_0+e_j)\) order. These 45 terms sum to \((18,9,9,9,18)\), zero modulo 9.
