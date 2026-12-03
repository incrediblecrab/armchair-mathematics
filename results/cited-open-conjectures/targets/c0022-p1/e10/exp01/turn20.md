REPORT:

**No counterexample was found.** Across 119 labelled primitive almost-simple action screens in degrees 257–4095, including overlaps, 1,460 orbital unions had diameter \(d\ge5\). Of these, 1,450 failed the distance-regularity test: vertices in the same BFS shell had different backward or forward neighbor counts. The remaining ten gave distinct realized intersection arrays. In every case, each eligible interior score was strictly below **both** endpoint scores, and \(R_d>R_{d-1}\).

The exact scores \(R_i=i^2(1-u_1)/(1-u_i)\), computed at the second-largest eigenvalue of each intersection matrix, were:

| Realized graphs | \(d\) | Eligible scores, in increasing order of distance |
|---|---:|---|
| \(J(n,5)\), \(11\le n\le15\) | 5 | \(3,\ 4,\ 5\) |
| \(J(n,6)\), \(n=13,14\) | 6 | \(4,\ 5,\ 6\) |
| Odd graph \(O_6\) | 5 | \(45/13,\ 160/31,\ 250/33\) |
| Odd graph \(O_7\) | 6 | \(240/49,\ 125/18,\ 180/19\) |
| Flag graph of the split Cayley hexagon \(H(3)\) | 6 | \(48/17,\ 45/11,\ 81/14\) |

The closest interior score was \(R_4/R_6=2/3\), attained by \(J(13,6)\) and \(J(14,6)\). As an independent check, BFS from **every one of the 1,456 flags** of \(H(3)\), with flags adjacent when they share a point or line, gave the array \(\{6,3,3,3,3,3;\,1,1,1,1,1,2\}\) and \(\theta_1=5\).

**Scope:** GAP’s primitive-group catalogue was unavailable, so the actions were constructed directly. The search did exhaust the rank-at-least-six **simple \(\mathrm{PSL}_2(q)\)** actions in the degree window, up to projective conjugacy, by auditing Dickson’s maximal-subgroup list: 43 torus, seven subfield, and ten exceptional parameter cases. None of their 1,177 unions of diameter at least five was distance-regular. That slice is ruled out; the broader almost-simple search was partial. The evidence favors the endpoint conjecture but does not prove it.
