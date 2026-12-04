REPORT:

**No counterexample. All 5,681,503 distinct eligible non-cut lifts in the specified search have \(\chi_f\le 9/4\).** This rules out the hypothesis for both requested passes; it does not settle Conjecture 1 beyond them.

| Search | Eligible non-cut lifts | Certified by a seed coloring plus a cut | Certified by direct terminal-mask colorings |
|---|---:|---:|---:|
| First seed, two dual defects | 115,398 | 110,545 | 4,853 |
| Second seed, two dual defects | 105,211 | 101,177 | 4,034 |
| First seed, exactly four pentagon edges, excluding prior lifts | 5,460,894 | 5,386,114 | 74,780 |

The two-defect pass exhausted all 100 face pairs at dual distance at least three and all 2,048 cuts per pair. The pentagon pass exhausted all \(5\cdot2^{25}\) increments: 5,484,986 were eligible, including 640 cuts and 23,452 previously tested non-cuts. Eligibility was exact: every old 9-cycle had to use a branch lengthened by two. Each retained graph has odd girth exactly 11, since the two paths replacing any one core edge form an 11-cycle.

For a reproducible direct certificate, take the first seed and lift to **`q=432544212245212344232323525344`** in the stated edge order. Use terminal masks `221, 1181, 1408, 1506, 1541, 2605` **twice each**, and `2338, 2386, 2594, 2682, 2906, 2930` **once each**, with bit \(v\) denoting terminal \(v\). Of these 18 colors, exactly eight occur at each terminal. On every edge \(e\), the common-color count \(r_e\) satisfies \(2(q_e-1)\le 8-r_e\le 2q_e\), so the sets extend along both private paths to an **\((18:8)\)-coloring**.

The same integer marginal and overlap checks, after clearing denominators, certified every direct pass; no numerical feasibility verdict was counted on its own. Consequently every tested lift satisfies \(4W\le9A\) for every nonnegative vertex weighting.
