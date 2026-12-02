REPORT:

**No counterexample in 403 exact tests.** Every \(M(K_n)\) for \(9\le n\le101\), and every \(\mathrm{PG}(r-1,q)\) for \(3\le r\le64\) and \(q\in\{2,3,4,5,7\}\), had only simple, strictly negative dual Chow zeros. These homogeneous families look unpromising as counterexample targets. The result supports Conjecture 7.3 but does not settle it.

I computed \(H^*\) with the residual-rank recurrence from the Möbius-weighted chain formula, then extracted \(\Gamma\) from \(H^*(x)=(1+x)^{r-1}\Gamma(x/(1+x)^2)\). Exact dyadic subdivision certified \(\lfloor(r-1)/2\rfloor=\deg\Gamma\) distinct negative roots in every case, reaching degree 49 for complete graphs and 31 for projective geometries. Each negative gamma root gives two distinct reciprocal negative roots of \(H^*\); when \(r\) is even, the remaining root is \(-1\).

Two rank-eight cases also have direct square-free Sturm certificates:

| Matroid | \(\Gamma(t)\) | \(V(-\infty)-V(0)\) |
|---|---|---:|
| \(M(K_9)\) | \(40320+2055688t+10985234t^2+7418160t^3\) | \(3-0=3\) |
| \(\mathrm{PG}(7,2)\) | \(268435456+2753294336t+5399935104t^2+1741381200t^3\) | \(3-0=3\) |
