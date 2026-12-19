REPORT: No counterexample exists at \(N=57\) or \(N=222\) when every prime factor of \(|q|\) belongs to \(S=\{2,3,5,7,11,13,17\}\), with **no bound on the exponents**. The exact maxima in this family are respectively **12** and **24**, both attained by \(a=1,q=24\).

| \(N\) | Hits needed to win | Distinct primitive seeds | Seed placements checked | Maximum hits |
|---:|---:|---:|---:|---:|
| 57 | 13 | 3,753 | 189,394 | 12 |
| 222 | 25 | 13,903 | 2,916,151 | 24 |

**Why the search is exhaustive.** Pairing consecutive index gaps in a putative win gives six disjoint two-gap blocks spanning at most 56 indices in total, or twelve spanning at most 221. Thus some triple has offsets \(0<i<j\) with \(j\le9\) or \(j\le18\), respectively. Its reduced root increments give a coprime \(S\)-unit triple \(u+(v-u)=v\). Starting from the Győry–Yu height bound, exact congruence-lattice certificates excluded valuations at least \((72,45,31,25,20,19,17)\), in the displayed prime order. Enumeration then gave **1,433** unordered triples and **2,865** oriented ratios. The largest denominator was \(27,295,744=78,125+27,217,619\).

Every resulting primitive seed was checked at every eligible placement by integer square root, including below the historical cutoffs. Above those cutoffs, **all 52 placements at \(N=57\) and all 1,462 at \(N=222\) had exactly three squares**. The paper’s primitive reduction preserves the hits without introducing a prime outside \(S\); a primitive window containing zero has \(|q|=1\) and cannot win.

This rules out the proposed smooth-difference route at both lengths. Any counterexample there must have a prime factor at least 19 in its primitive difference. The unrestricted conjecture remains open.
