REPORT:
No surviving degree-marked forest admits a pair of mixed blocks whose witness masks cover all 11 heavy edges. Both order-14 tuples are excluded: \((7,7)\) fails even when each edge can choose its witness independently; the last 175 cases for \((6,8)\) fail when the witnesses must use the same two blocks.

| Count | \((7,7)\) | \((6,8)\) |
|---|---:|---:|
| Color-preserving forest classes | 1,981 | 1,602 |
| Degree-mark placements tested | 97,069 | 33,642 |
| Rejected by mixed-degree bounds | 16,119 | 6,994 |
| Rejected by component capacity | 55,690 | 18,332 |
| Rejected by leaf slack | 8,340 | 2,845 |
| Rejected for lack of an individual witness option | 16,920 | 5,296 |
| Rejected by exact block-pair test | 0 | 175 |
| Covering pairs surviving | **0** | **0** |

For the exact test, I labeled each block’s low endpoints along a perfect matching, imposed the marked incidence totals, and required exactly three triple supports and otherwise quadruples. A high-side set \(U\) could witness \(xy\) only if \(x\) was the unique neighbor of \(y\) in \(U\) and exactly \(|U|+3-|N_F(U)|\) supports met \(U\). Requiring the two masks to OR to \(2047=2^{11}-1\) was **UNSAT in all 175 cases**, without imposing joint spending or connectivity. Thus no low-low bijection or contraction remained for the 106 deletion checks.

There is no counterexample in these tuples. Conditional on the earlier exclusions in the research log, a \(k=3\) counterexample now requires **at least 15 vertices**. This does not settle the higher-\(k\) question.
