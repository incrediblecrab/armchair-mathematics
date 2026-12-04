REPORT:

No counterexample among the **2,456 admissible triples**, covering 171 orders from 24 to 199. The unique closest comb was \((m,d,k)=(6,1,3)\): take \(P_6\) and attach three leaves to each vertex. At order 24 the smallest-gap balanced double comet was \(C(5,14)\). The certified family-minimum ratio was
\[
2266.059187410
<\frac{g(\mathrm{comb}(6,1,3))}{g(C(5,14))}
<2266.059187411.
\]
Every other comb had ratio greater than **3,380** against the best comet of its own order.

With \(D=2^{72}\), the exact gap certificates at order 24 were:

| Tree | Strict lower bound on \(Dg\) | Strict upper bound on \(Dg\) |
|---|---:|---:|
| Six-hub comb | 1836977791076578310874 | 1836977791076578310876 |
| \(C(5,14)\) | 810648636753380436 | 810648636753380438 |

Every other order-24 comet had \(Dg>1160569854967550371\). The comb bounds came from dyadic bisection using the path Sturm count at \(F(z)\), which counts eigenvalues above \(z\) by Schur inertia. For the comet comparisons, exact weighted-path Sturm counts isolated the best gap where needed; elsewhere an exact upper bound on \(g(C(5,n-10))\) sufficed to certify the ratio lower bound.

For every represented order \(n\ge40\), the ratio exceeded **18 million**. The many-hub mechanism is ruled out throughout the requested window; this does not settle the conjecture for other trees.
