REPORT:
No counterexample: at \((n,p,q)=(13,2,3)\), the best nonempty trade adding at most three matched-triple orbits has **605 sets**, 45 short of the all-split product benchmark **650**. No trade tied the benchmark.

| Outside orbits added | Compatible choices | Maximum family size | Best net gain |
|---:|---:|---:|---:|
| 1 | 172 | 604 | −46 |
| 2 | 8,192 | 605 | −45 |
| 3 | 209,029 | 547 | −103 |

For all 660 orbits, the computation tested every orbit pair, including self-pairs, over all 24 relative row permutations. It required at least two common ones and three common zeros, then retained every product orbit compatible with all additions. The proposed \((000,110,101,011;0)\) orbit meets both thresholds exactly, but its 24 sets force **508** product sets out.

The best trade is reproducible without the enumeration. Let \(X\) be the four first-column coordinates, \(Y=[13]\setminus X\), and \(C\subset Y\) the four third-column coordinates. Start with \(|F\cap X|\ge3,\ |F\cap Y|\le3\). Add the five sets with \(|F\cap X|\ge3\) and \(F\cap Y=C\); these form two orbits of weights 4 and 1. The conflicting product sets are exactly those for which \(F\cap Y\) is a triple disjoint from \(C\): such a triple leaves only two common zeros in \(Y\), and the added set with all of \(X\) leaves none in \(X\). This deletes \(5\binom{5}{3}=50\) sets, giving \(650-50+5=605\). Direct pair checks give minimum common ones **2** and minimum common zeros **3**.

This rules out all one-, two-, and three-orbit trades from the specified product, including trades that omit the proposed orbit. It does not rule out larger trades or settle the conjecture.
