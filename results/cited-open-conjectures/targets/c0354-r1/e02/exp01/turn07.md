REPORT: No counterexample. For every integer \(p,q\ge2\) and every slack \(s=n-p-q\) from 4 through 11, the exact search gives \(2^n w(n,p,q)=P\), the best product cardinality. These are **unrestricted exclusions**, not just failures to improve a chosen product: shifting preserves cardinality and both constraints, and the graph includes every shifted feasible family.

The computation grouped words by their \(u\) zeros in the first \(p\) coordinates, middle \(s\)-bit word \(z\), and \(v\) ones in the last \(q\) coordinates. Each profile has weight \(\binom pu\binom qv\). Writing \(T_z(j)\) for its middle prefix count and \(H=\max_j(T_z(j)+T_{z'}(j)-j)\), the two exact edge tests were \(H\ge u+u'\) and \(H+s-|z|-|z'|\ge v+v'\), including self-pairs. The maximizing cut could differ for every pair.

| Slack | Profiles | Distinct closed neighborhoods | Search nodes | Unresolved leaves or branches |
|---:|---:|---:|---:|---:|
| 5 | 62 | 49 | 41 | 0 |
| 7 | 300 | 233 | 207 | 0 |
| 9 | 1,398 | 1,041 | 1,171 | 0 |
| 11 | 6,356 | 4,497 | 32,639 | 0 |

The bounds cover **all** \(p,q\ge2\), not just a finite grid. Each pruned node’s total weight was a polynomial in the binomial basis. On each parameter region, exact coefficient comparisons bounded it by a split product or a rational convex combination of split products, hence by \(P\); finite boundary points were checked directly. Each preceding even slack follows by adjoining a free coordinate: this doubles a candidate’s size, and Katona’s split formula gives \(P_{2d+1}=2P_{2d}\).

At slack 13, completed searches also gave exact maxima for \((p,q)=(2,6),(3,3),(3,4),(3,7),(8,13),(24,24)\): respectively **68,850; 33,800; 46,052; 112,824; 1,192,426; and 40,969,352**. At slack 15, \((2,8)\) gave **604,600**. All equal \(P\). The slack-13 searches for \((2,2),(2,3),(2,4)\) timed out and are **not** exclusions.

Pair-dependent prefix cuts therefore cannot beat the product anywhere in the slack-4-through-11 range. The larger completed cases also favor the conjecture, but they do not settle it in general.
