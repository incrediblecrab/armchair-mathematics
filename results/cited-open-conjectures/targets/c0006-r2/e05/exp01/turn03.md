REPORT:
**The downward-counterexample hypothesis is ruled out: \(R_{\mathrm{ord}}(\mathrm{MC}_3,\mathrm{AP}_{12})=28\), as conjectured.** The following colouring avoids both graphs on 27 vertices, proving \(R\ge28\). The supplied upper bound gives \(R\le28\).

**Colouring.** Label vertices \(1,\ldots,27\) from left to right by the word \((BA)^5B\,E^6(CD)^5\). Identify \(A,B,C,D,E\) with \(0,1,2,3,4\). Colour an edge red exactly when its labels differ by \(\pm2\bmod 5\); colour every other edge blue.

**Exact certificate.** Enumeration found **0 red triangles** among all 2,925 triples and **0 blue \(\mathrm{AP}_{12}\)** among all 17,383,860 sorted 12-subsets. On each subset the walk tested, in vertex ranks, was \(1,12,2,11,3,10,4,9,5,8,6,7\). An independent interval count also gave zero, while finding 96 blue \(\mathrm{AP}_{11}\) copies.

The selector search left all anchor positions free. After 64 violated path clauses were added, it returned the colouring above, with 146 red edges and anchor \(v=1\). Its red neighbourhood is the blue 11-clique \(\{12,13,14,15,16,17,19,21,23,25,27\}\). Thus the forced anchor exists but does not force a blue path on 12 vertices.
