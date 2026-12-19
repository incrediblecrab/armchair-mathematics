REPORT:

**No counterexample. The specified four-site pattern forces \(H(1)\ge4\), without a partition-size cutoff.** The obstruction occurs before imposing the stretched-hive condition, so it excludes both separator signs at \(m=2,3\), and in fact at every scale.

Write \(u=h_2-h_1=(a,b,c,d)\) in site order \(p,q,r,s\). The exposures give \(a\le-1\) and \(b\ge1\). Projecting the 84 rank-eight rhombus inequalities onto these sites gives 21 distinct nonzero normals. Checking them gives this explicit fourth base hive:

| Exhaustive case | Fourth hive | Minimum slack before the move among damaged rows, at least |
|---|---|---:|
| \(c\le0,\ d\le0\) | \(h_1+e_q\) | 1 |
| \(c\le0,\ d\ge1\) | \(h_1+e_q+e_s\) | 1 |
| \(c\ge1,\ d<b+c-a\) | \(h_2+e_p\) | 1 |
| \(c\ge1,\ d\ge b+c-a\) | \(h_2-e_s\) | 2 |

Every damaged inequality loses exactly one unit of slack. For a projected normal \(k\), the starting slack is at least \(-k\cdot u\) at \(h_1\), or \(k\cdot u\) at \(h_2\), because the other hive satisfies the same inequality. These bounds give the last column. Each move preserves the boundary. A move from \(h_1\) retains its uniquely maximal \(p\)-coordinate; a move from \(h_2\) retains its uniquely maximal \(q\)-coordinate. Thus the new hive differs from all three prescribed hives.

The full joint Hilbert bases were not enumerated. For one certified height-one generator in each case \((m,\mathrm{sign})=(2,+),(2,-),(3,+),(3,-)\), exhaustive hive and LR-tableau counts agreed on \((H(1),H(m))=(7,26),(10,50),(5,30),(5,30)\), respectively. The fourth-hive certificate, not these samples, rules out the hypothesis as a route to a counterexample. It does not settle KTT for other patterns.
