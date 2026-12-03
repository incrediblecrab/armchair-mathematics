REPORT:

**Neither stored witness lifts to a counterexample.** Across all 65,780 expansions for \((5,7)\), the minimum longest blue alternating path had **7 vertices**; across all 17,550 expansions for \((4,9)\), it had **9 vertices**. In both cases, even the best expansion contains the forbidden path.

| \((k,\ell,N)\) | Expansions attaining minimum | Base vertices receiving extras in one minimizer, one-based | Red \(\mathrm{MC}_k\) copies | Blue \(\mathrm{AP}_\ell\) copies |
|---|---:|---|---:|---:|
| \((5,7,27)\) | 5,578 | \(1,2,9,9,14\) | 0 of 80,730 tuples | 17 of 888,030 tuples |
| \((4,9,28)\) | 1,613 | \(1,8,16,19\) | 0 of 20,475 tuples | 20 of 6,906,900 tuples |

Every expansion was scored using only \(\max_i L(i,N)\), so reflected paths were not counted. The copy counts in the table were independently enumerated on increasing tuples for the indicated minimizers. Red cycles are absent throughout: selecting two vertices from one consecutive clique forces a blue edge between consecutive cycle vertices; otherwise a red cycle would project to one in the base witness.

This rules out these two duplication families, not other colourings at 27 or 28 vertices. Conjecture 4.13 remains unresolved.
