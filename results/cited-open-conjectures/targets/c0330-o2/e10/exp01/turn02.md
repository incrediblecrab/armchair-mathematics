REPORT:

**No counterexample survived.** For \(k=6,\ n=s+15\), strict improvement requires \(E=e(\overline G)\ge92\), since \(\operatorname{sat}(15,P_6)=14\). The exact marked-core computation excludes two repair omissions at distance four: **0 of 9 zero-slack cases and 0 of 81 one-slack cases survived.**

The counts are pairs \((e(A),e(B))\) within each slack class, not counts of graphs. When one core is deficient, it is placed on the \(B\) side.

| Slack location | Projected pairs | Pass \(A\)-degree budget | Pass incident repair |
|---|---:|---:|---:|
| None | 9 | 0 | 0 |
| Degree deficit in \(I\) | 9 | 3 | 0 |
| Edge inside \(I\) | 9 | 6 | 0 |
| Hole between \(A,B\) | 9 | 3 | 0 |
| Core deficit | 18 | 0 | 0 |
| Edge inside \(C\) | 36 | 18 | 0 |

**The decisive obstruction is independent of the 31 neighborhood multiplicities.** Put \(O=I\cup A\). In every pair passing the degree budget, some \(i\in I\) has degree 11, no neighbor in \(I\), and exactly three neighbors in \(A\). Repair an edge \(ia\) to one of those three neighbors. The new omission \(T\) must omit at least four of the eight neighbors outside \(O\), since the repaired degree is at most four. By the supplied distance bound, \(T\) is therefore exactly distance four from \(O\).

Let \(x=|I\setminus T|\). At least six neighbors of \(i\) must be omitted, all outside \(I\), so \(x\ge2\). Since \(a\) also survives and only four vertices of \(O\) survive, \(x\le3\). The common omission \(Z=O\cap T\) thus contains \(5-x\) vertices of \(I\) and \(x\) of \(A\). For \(x=2,3\), respectively, counting forced edges inside \(Z\) gives lower bounds **\((2,3)\)** in the degree-deficit and internal-edge classes, and **\((3,4)\)** in the cross-hole and \(C\)-edge classes. But the distance-four slack identity for \(O,T\) requires \(e(Z)\le93-E\le1\). Hence none of the 30 pairs passing the degree budget admits the required repair.

Combined with the supplied reductions for the other distances and degrees, this closes the slice at \(\operatorname{sat}(s+15,K_s\vee P_6)=\binom{s}{2}+15s+14\) for \(s\ge4\). It does not settle the general conjecture.
