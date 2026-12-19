REPORT:
**No counterexample was found. For antipodal covers of degree \(r\ge3\), the exact tests exclude every diameter through \(14\), without a valency cutoff.** The first case left open is \(r=3,d=15\). The evidence favors the endpoint conjecture but does not prove it.

| Quotient search | Formal folds enumerated | Monotone, integral layers | Beat \(d\) | Same index beat both endpoints | Passed multiplicities among those winners |
|---|---:|---:|---:|---:|---:|
| 727 distinct quotient arrays, quotient diameter \(5\)–\(14\), valency \(\le256\) | 51,351 | 2,244 | 453 | 427 | 0 |
| 1,340 additional high-valency classical quotient arrays, even folds only | 1,422 | 1,327 | 1,179 | 71 | 0 |

**The strongest false positive has an exact obstruction.** All 427 winners in the first search came from proposed diameter-13 triple covers of split Cayley hexagon flag graphs. Of these, 236 passed every intersection-number test; all 236 had an irreducible degree-seven new eigenvalue polynomial and a nonrational required multiplicity.

For a reproducible example, take the flag graph of the split Cayley hexagon of order \(47\), with flags adjacent when they share a point or line. Set \(r=3,t=18\). The proposed cover array is
\[
\{94,47,47,47,47,47,36,2,1,1,1,1,1;\
1,1,1,1,1,2,18,47,47,47,47,47,94\}.
\]
The layer recurrence bounds \(\theta_1\) between \(119991/2048\) and \(60019/1024\). With \(x=u_1(\theta_1)\) and \(y=u_2(\theta_1)\), the two comparisons for \(i=11\) give
\[
25-169y\ \ge\ \frac{31347393}{98566144}>0,\qquad
121x-144y-46\ \ge\ \frac{51669761}{6160384}>0.
\]
Thus **the same index really does beat both endpoints on the array**. But the array cannot be realized over this quotient. Every flag lies on two star cliques, each edge lies on one, and every triangle lifts closed because distinct vertices of a fiber are at distance \(13\). The lifted vertex–clique incidence matrix would therefore satisfy \(NN^\mathsf T=A+2I\). Yet the monic degree-seven new layer polynomial has \(P(-2)=6t=108>0\), forcing a root below \(-2\). This contradiction excludes the entire odd-fold flag family for every \(t>0\), not just the sampled orders.

**The diameter exclusion goes beyond the catalogue.** For \(11\le d\le14\), only \(r=3,\ i=d-2\) can win. Rational subdivision of the two strict score inequalities and the cosine recurrence left no exceptional local-parameter triples. In the claw case the surviving necessary conditions force exactly three large cliques per vertex, each of size at least five; in the claw-free case they force two. For odd folds this would give the cover and quotient the same least eigenvalue, contrary to strict interlacing. For even folds a claw is unavoidable, and the three-clique incidence matrix forces least-eigenvalue multiplicity at least \(2|X|/5\), exceeding the fiber-constant dimension \(|X|/r\).

The same exclusion transfers to \(d\ge14\) whenever \(196r(d-1)\ge39d^2\). Thus the first diameters not excluded for \(r=3,4,5,6\) are respectively \(15,20,25,30\). The low-diameter part of the hypothesis is ruled out; at larger diameters, **none of the 71 additional formal winners survived even the multiplicity test**.
