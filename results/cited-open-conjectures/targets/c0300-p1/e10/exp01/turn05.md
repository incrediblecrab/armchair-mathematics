REPORT:

**No counterexample.** All 12,400 triangle-free cubic planar polyhedra on 26 vertices satisfy \(\chi_f\le 13/5\), and exactly two attain \(13/5\). All 90 fullerenes of even orders 26–40 satisfy \(\chi_f\le 28/11\). These maxima fall short of \(8/3\) by \(1/15\) and \(4/33\), respectively. The weighted-obstruction hypothesis is ruled out for these graphs, not for triangle-free subcubic planar graphs in general.

**Coverage and exactness.** The order-26 graphs were generated as duals of minimum-degree-four simple triangulations on 15 vertices. Their rooted count, summing \(156/|\operatorname{Aut}(G)|\) over the 12,400 classes, was \(1{,}812{,}281\), matching the independent inclusion–exclusion count. The fullerene enumeration matched the supplied count at each order. For every graph, a rational mixture of independent sets, averaged over automorphisms, certified an upper bound on \(\chi_f\). Integer vertex weights and an exact maximum independent-set weight certified the matching lower bound. No LP result was left uncertified.

| Family | Exact results |
|---|---|
| Order-26 polyhedra | 188 below \(5/2\); 12,197 at \(5/2\); 15 above. The latter values were \(48/19\) (1 graph), \(28/11\) (4), \(23/9\) (1), \(18/7\) (7), and \(13/5\) (2). |
| Fullerenes, orders 26–40 | 87 at \(5/2\); one at \(68/27\) (order 28); two at \(28/11\) (orders 28 and 30). |

**Rebuildable extremal certificate.** Take graph6 `YR?WAM?GG@?@???@_???A??KI?GC@A??E????A_G??B??S@A?C??D??_`. With unit weights, exact include/exclude recursion gives \(W=26\), \(A=\alpha=10\), hence \(\chi_f\ge 26/10=13/5\). For the reverse inequality, sample a decimal vertex mask with the following multiplicities, then apply one of the graph’s four automorphisms uniformly. Bit \(v\) denotes graph6 vertex \(v\), numbered from zero.

`4249171:1, 6343251:2, 27855433:3, 11078233:1, 21304969:1, 34264201:1, 1628564:2, 18504068:2`

Every mask is independent. Each vertex occurs in exactly 20 of the 52 equally weighted images, giving marginal \(5/13>3/8\). Thus even on an extremal graph, **no choice of nonnegative vertex weights** can yield \(3W>8A\).
