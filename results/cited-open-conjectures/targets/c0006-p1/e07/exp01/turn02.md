REPORT:
The downward hypothesis is false: both anchor-degree SAT instances admit the same 27-vertex colouring. It proves \(R_{\mathrm{ord}}(\mathrm{MC}_3,\mathrm{AP}_{12})\ge 28\). Together with the supplied upper bound of 28, this confirms Conjecture 4.13 at \((3,12)\).

**Witness:** Label vertices \(1,\ldots,27\) in order by the digits of `022020020204444441313131331`. Colour an edge red exactly when its labels differ by \(\pm1\bmod 5\); colour it blue otherwise. The red edges \((12,1)\) and \((18,2)\) have endpoint degrees \((11,11)\) and \((11,10)\), respectively.

**Exact certificate:** The colouring has 146 red edges. Independent enumeration found **0 red triangles** among all 2,925 triples and **0 blue \(\mathrm{AP}_{12}\)** among all 17,383,860 twelve-subsets, testing each in traversal rank order \(1,12,2,11,3,10,4,9,5,8,6,7\).
