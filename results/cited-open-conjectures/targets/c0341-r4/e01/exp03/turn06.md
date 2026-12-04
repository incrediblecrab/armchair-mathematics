REPORT:

**No counterexample was found.** The 14 eligible parity-defect templates are ruled out for every even \(d\ge2\). The unrestricted search came closer: one quarter-turned double has odd girth \(13\) and exact \(\chi_f=68/31\), below the conjectured \(11/5\) by \(1/155\).

For each eligible defect template, the exact feasible projection onto \(q=1/d\) was \([0,1/2]\), even at the stronger fractional ratio \((4d+1)/(2d)\). This ratio is **exactly** \(\chi_f\): every cycle-length slope is at least \(4\), and the parity lift gave odd girths \(9\) at \(d=2\) and \(17\) at \(d=4\). An odd cycle attaining \(17\) must therefore have length \(4d+1\) for every even \(d\), giving the matching lower bound. The other two templates had an odd cycle of length \(4d-1\) and were ineligible.

| Odd girth | Conjectured bound | Largest exact \(\chi_f\) among 160 unrestricted tubes | Distinct capped halves | Certified upper bound for every pairing of those halves |
|---:|---:|---:|---:|---:|
| 7 | \(5/2\) | \(17/7\) | 248 | \(47/19\) |
| 9 | \(7/3\) | \(16/7\) | 243 | \(44/19\) |
| 11 | \(9/4\) | \(20/9\) | 246 | \(56/25\) |
| 13 | \(11/5\) | \(24/11\) | 244 | \(101/46\) |

The last column covers **120,793 unordered pairings**, including self-pairs, in any seam rotation. With palette mass \(2K+1\) and vertex mass \(K\), both opposite-pair intersection deficits on the unit square were fixed to \(1/3\). Those deficits determine the full seam distribution, so the two colorings glue. The unrestricted optima were checked with rational primal and dual solutions, using full four-vertex seam marginals and the path constraints \(K-z\le s\) for length \(2s\) and \(z\le s\) for length \(2s+1\). Odd girths were computed in the weighted parity lift, not inferred from faces.

**Rebuild the \(68/31\) near miss:** Use three rings \((i,j)\), \(0\le i\le2\), with columns \(j\) modulo four. In increasing ring and column order, the cyclic edge lengths are `(1,1,1,1; 11,11,3,3; 11,1,11,3)`. Between successive rings, the lengths from \((i,j)\) to \((i+1,j)\) are `(3,2,1,5; 1,1,11,1)`, and those from \((i,j+1)\) to \((i+1,j)\) are `(9,1,11,7; 1,1,1,9)`. Cap ring 2 with a unit edge between columns 1 and 3. Replace each edge by a private path of its indicated length. Glue two copies along ring 0 with a one-column rotation. The graph has girth \(4\) and odd girth \(13\).

The parity-defect route is dead for the tested templates. Variable lengths and rotated caps narrowed the gap, but every certified value remained on the conjectured side; the general conjecture is unresolved by this search.
