REPORT:

**No counterexample was found.** Across three few-block construction batches, 516,665 cases exceeded \(\binom nd\) in size. Every one shattered a \((d+1)\)-set. The hypothesis looks unpromising in the tested ranges; this does not settle the conjecture.

| Construction | Families tested | Above \(\binom nd\) | Rejected by one orbit | Rejected only by combining orbits |
|---|---:|---:|---:|---:|
| Mixed-rank threshold and shadow swaps | 44,993 | 19,857 | 13,862 | 5,995 |
| Nine-cell rank tables | 511,737 | 359,657 | 350,121 | 9,536 |
| Two-marker crossing penalties | 186,647 | 137,151 | 134,480 | 2,671 |

Counts are distinct within each parameter job. For a probe with block counts \(s\), a trace with counts \(t\le s\) occurs exactly when some retained vector \(f\) satisfies \(t_i\le f_i\le t_i+m_i-s_i\) in every block. A separate search over **all** orbit unions, not just the listed rules, certified the exact maximum \(\binom nd\) for **4,832 of 4,888** tested block-capacity and dimension pairs with two to four blocks and \(10\le n\le24\). The other 56 were not certified by that run.

**Closest positive shadow swap: excess 5, but VC-dimension 10 rather than 7.** Take consecutive blocks of sizes \((5,6,6,7)\). Retain every 10-set whose count vector \(f\) satisfies exactly one of \(f_1\ge1\) and \(f_2+f_4\ge6\), and also satisfies \(\sum_i\min(f_i,m_i-f_i)\le7\). Add every 7-set contained in no retained 10-set. This gives a Sperner family of \(337{,}529+8{,}580=346{,}109\) members, versus \(\binom{24}{7}=346{,}104\).

For an exact rejection certificate, take \(S\) to be three points of block 3 and all seven points of block 4. For each fourth-block trace size \(b\in\{0,1,2,3,5,6,7\}\), a retained orbit has \(f_3=3,\ f_4=b\), so it realizes every trace on the three probe points and every choice of \(b\) points in block 4. For \(b=4\), the retained vectors \((0,4,2,4)\) and \((0,2,4,4)\) cover third-block trace sizes \(0\)–\(2\) and \(1\)–\(3\), respectively. Thus all \(2^{10}\) traces occur. No larger set is shattered because every member has size at most 10.
