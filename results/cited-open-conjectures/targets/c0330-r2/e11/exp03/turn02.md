REPORT:

**The four-incidence trade on \(T\) is ruled out.** Of the 3,040,933,728 labeled trades, 146 passed the distance filter and were target-free. **None of those 146 repaired even one of its four deleted cross edges.** All trades had 71–74 edges, below the conjectured benchmark \(6+56+\operatorname{sat}(14,P_7)=75\).

| Internal edges added | Orbits of additions under \(\mathrm{Aut}(T)\) | Labeled trades passing distance filter | Of those, target-free | Of those, repairing any deleted cross edge |
|---:|---:|---:|---:|---:|
| 0 | 1 | 0 | 0 | 0 |
| 1 | 10 | 0 | 0 | 0 |
| 2 | 159 | 2 | 2 | 0 |
| 3 | 2,263 | 272 | 144 | 0 |

The distance filter is necessary: if a marked vertex \(x\) is more than two steps from \(y\) in \(J\), the missing pair \(xy\) has no common internal neighbor and at most three common center neighbors. Adding \(xy\) therefore cannot create a first target, since every edge of \(K_4\vee P_7\) lies in a \(K_6\).

For the surviving trades, I rejected any unmarked \(P_7\), then tested target-freeness and each cross-edge repair by checking every possible \(K_4\) center for a seven-vertex path in its common neighborhood. No trade reached the internal-repair stage. This excludes the specified family, not a counterexample elsewhere at \((s,k,n)=(4,7,18)\).
