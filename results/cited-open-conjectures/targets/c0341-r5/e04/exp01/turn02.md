REPORT:

**No unit-weight counterexample.** At every depth \(t=1,\ldots,8\), the minimum independence number after surgery was exactly \(3t+6\), one above the required \(3t+5\). Thus the best margin was \(3(7t+12)-7(3t+6)=-6\) at every depth, worse than the seed’s \(-1\).

Across 452 deleted-edge/face-boundary choices, 1,065,816 noncrossing placements passed the odd-girth test. Parity-distance checks included cycles using both inserted paths. An exact independent-set dynamic program on the edge-deleted seed, with the two path bonuses, gave:

| Path endpoints | \(A=3t+6\) | \(A=3t+7\) |
|---|---:|---:|
| Four distinct vertices | 470,864 | 249,624 |
| One shared vertex | 217,856 | 127,472 |

A reproducible minimum at \(t=8\): write the initial path as \(u_0-m-v_0\), delete \(v_0u_1\), and insert a length-2 path from \(u_0\) to \(v_0\) and a length-3 path from \(u_0\) to \(m\) in the opened face. The resulting graph has odd girth \(9\), \(68\) vertices, and independence number \(30\), giving the unit-weight lower bound \(34/15<7/3\).

This rules out the proposed unit-weight certificate throughout the tested range. It does not rule out nonuniform weights or settle the conjecture.
