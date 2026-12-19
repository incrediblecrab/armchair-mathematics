REPORT:

**No counterexample.** The \(d=11\) branch with seven inverse shift pairs of overlap seven and all other nonzero overlaps smaller is impossible at every odd modulus. Neither target profile occurs, so there are no affine classes requiring a clique search.

| Modulus | Labelled 11-subsets checked | Required inverse-pair profile | Matches |
|---|---:|---|---:|
| 17 | 12,376 | Seven 7s and one 6 | 0 |
| 19 | 75,582 | Seven 7s and two 3s | 0 |

For every 11-subset \(D\), the enumeration computed \(r_s=|D\cap(D+s)|\) by cyclic bit rotation for \(1\le s\le(n-1)/2\), checking that the sum was \(\binom{11}{2}=55\). At order 17, every block had some overlap at least eight. At order 19, among blocks with all overlaps at most seven, the largest number of inverse pairs attaining seven was **five**, attained by 1,026 labelled blocks.

These two moduli suffice. Let \(T\) consist of zero and the fourteen shifts of overlap seven. For \(x,y\in T\), the sets \(D\cap(D+x)\) and \(D\cap(D+y)\) share at least \(7+7-11=3\) points, so \(r_{x-y}\ge3\). Only \(55-49=6\) units of overlap remain outside \(T\), giving \(|T-T|\le19\). Kneser’s theorem gives its stabilizer order at least \(30-19=11\); hence \(T-T\) is a single stabilizer coset containing zero, a subgroup \(K\) of odd order 15, 17, or 19. Splitting \(D\) across \(K\)-cosets would give at least ten unordered cross-coset pairs, exceeding the six available. Thus \(D\) lies in one coset. Order 15 accounts for only 49 of its 55 pairs; orders 17 and 19 force exactly the profiles tested above.

This closes the proposed branch, not the general density conjecture.
