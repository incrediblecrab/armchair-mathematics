REPORT:

**No counterexample.** All 18 stabilizer orbits in H2 pass, covering all 9,350 contraction/deletion choices for the three representative octad pairs. Every rank-nine minor has eight simple negative dual Chow zeros; every rank-eight minor has seven. This exhausts H2, not Conjecture 7.3.

The specified generator produced 759 octads. For intersections \(j=0,2,4\), the ordered-pair stabilizers had orders \(10752,720,1152\), respectively. I computed flats by binary rank and \(G\) by Theorem 4.9. For every orbit, the full \(H^*\) agreed coefficient by coefficient with an independent computation using Propositions 4.6–4.7.

These are all nine distinct polynomials, given by ascending coefficients of \(G\), so that \(H^*(x)=\sum_i g_i x^i(1+x)^{r-1-2i}\). The last three columns give individual orbit sizes for each intersection.

| Rank | \((g_0,g_1,\ldots)\) | \(j=0\) | \(j=2\) | \(j=4\) |
|---:|---|---:|---:|---:|
| 9 | (3892, 808644, 10580956, 19663373, 3082681) | 1792 | 120 | — |
| 9 | (3808, 788900, 10347957, 19300702, 3037041) | 1344, 672 | 180 | — |
| 9 | (3920, 816945, 10682733, 19836576, 3107701) | 112 | — | 4 |
| 8 | (1800, 175655, 1233069, 992043) | 448 | — | — |
| 8 | (1702, 165310, 1171123, 952752) | 336, 168, 336 | 45 | — |
| 8 | (1905, 188732, 1307402, 1026770) | 28 | — | 1 |
| 8 | (1786, 174003, 1224957, 988752) | 2688 | 180 | — |
| 8 | (1870, 182685, 1278381, 1023810) | 448 | — | — |
| 8 | (1828, 178455, 1253325, 1008858) | 448 | — | — |

**Exact root certificate.** Every quartic \(G\) was square-free with Sturm variations \((V(-\infty),V(0))=(4,0)\); every cubic gave \((3,0)\). Common rational cuts also certify the result directly from the table: all quartics have signs \(+,-,+,-,+\) at \(-\infty,-1,-1/3,-1/12,0\), and all cubics have signs \(-,+,-,+\) at \(-\infty,-1,-1/7,0\). Each negative root \(t\) yields two distinct negative reciprocal Chow zeros via \(t(1+x)^2=x\); rank eight has the additional simple zero \(-1\).

Increasing overlap produced **no polynomial absent from the disjoint case**. In particular, contracting `0x128010` and deleting `0x2160` leaves \(\{0,1,2,3\}\) simultaneously a circuit and a cocircuit, yet gives exactly the same \(G\) as a size-28 disjoint-pair orbit. The proposed overlap mechanism changes the distinguished configuration without forcing a root collision.
