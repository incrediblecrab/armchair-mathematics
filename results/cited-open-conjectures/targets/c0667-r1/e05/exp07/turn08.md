REPORT:

**No counterexample in 1,314,822 layouts.** Across every order \(35\le n\le199\), the smallest certified ratio \(g(T)/G_n\) was between **8.546474570 and 8.546474571**. The closest tree was reflection-symmetric; staggering either the sites or the arm lengths made the best ratio worse. This hypothesis is ruled out within the sweep, not for arbitrary trees.

The sweep covered every feasible hub leaf count \(k\), two distinct interior sites within four edges of the bridge midpoint, and independent arm lengths \(j,l\in\{1,2,3\}\), counting layouts up to bridge reversal. To reconstruct a row, start with the path \(0,\ldots,d\), attach \(k\) leaves at each endpoint, and attach paths of \(j,l\) edges at \(u,v\), respectively. Each class minimum was unique up to reversal. The last column gives an exact enclosure \([a,a+10^{-9}]\) by its lower endpoint \(a\).

| Class | \((n,k,d)\) | \((u,j;\ v,l)\) | \(a\) for \(g(T)/G_n\) |
|---|---|---|---:|
| Reflected sites, equal arms | (35,6,20) | (6,1; 14,1) | 8.546474570 |
| Site stagger only | (35,6,20) | (9,1; 10,1) | 9.438407508 |
| Length stagger only | (35,6,19) | (9,1; 10,2) | 20.313579688 |
| Both staggers | (36,6,20) | (9,1; 10,2) | 24.118998783 |

For the closest tree, exact adjacency inertia gives \(2^{72}g(T)\in[1324628550663655,1324628550663656]\); its comparator is \(C(7,21)\), certified against every order-35 comet. The sweep used rational gap bounds to discard strict losers and integer determinant signs at dyadic points to isolate the two largest roots for close comparisons. No nodal-edge assumption was needed.

At \(n=36\), the proposed length-stagger and site-stagger seeds had ratios to \(G_{36}=g(C(7,22))\) in \([22.128344,22.128345]\) and \([35.869758,35.869759]\), respectively. Keeping the defect offsets **and \(k\)** fixed isolates the effect of bridge growth: relative to the same-order, same-\(k\) comet, the squared ratios tend to \(13656300/27889\) and \(2062625/2209\), respectively. Thus even before optimizing the comparator’s \(k\), the gap penalties approach factors of **22.13** and **30.56**, not one.
