REPORT:

**No counterexample occurs in this family.** All 50,388 twelve-factor choices, covered by 154 affine orbits, give connected 12-regular graphs that are 5-extendable but not minimal. In every orbit, **0 of 120 edges** had a factor-supported deletion witness, and **0 of 120** had an unrestricted witness. Every single-edge deletion preserves 5-extendability.

The exact matching-count recurrence gave \(P(S)\ge 4\) for every ten-set in every graph, with equality attained. For each edge \(e=xy\), the search checked the 126 factor-supported sets and then all \(\binom{18}{8}=43{,}758\) ten-sets containing \(x,y\). In every case \(P(S)-P(S\setminus\{x,y\})>0\): at least one perfect matching of \(S\) avoids \(e\).

For a reproducible example, select factor labels \(7,8,\ldots,18\) and delete \(e=\{0,1\}\). The minimum number of surviving perfect matchings over ten-sets containing \(e\) is **5**, attained at \(S=\{0,1,2,4,6,8,10,15,17,\infty\}\), with count triple \((6,1,15)\). This rules out the proposed construction, not the conjecture.
