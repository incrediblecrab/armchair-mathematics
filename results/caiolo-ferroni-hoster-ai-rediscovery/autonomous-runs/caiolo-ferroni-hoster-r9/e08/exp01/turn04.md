REPORT:

**No counterexample.** For every rank \(7\le r\le100\), every prime \(p\), every choice \(2\le s_i\le p\), and every feasible relaxation count \(0\le k\le B\), the dual Chow polynomial has **\(r-1\) distinct negative roots**. The computation covers arbitrary unequal leg sizes, not just sizes \(2\) and \(p\).

The key finding is that the relaxation direction provides root separators independent of both \(k\) and the leg sizes. Write \(G_B\) for the fully relaxed gamma polynomial. The flag increment gives
\[
G_k=G_B-(B-k)\Delta_r,\qquad \Delta_r=\gamma(A_r),
\]
where \(A_r\) is the Eulerian polynomial. I computed \(G_B\) from \(H^*=Q^{-1}Z\), grouping proper flats into partial transversals and unions of full legs. It is symmetric and multiaffine in \(u_i=s_i-2\). Thus only \(r\) coefficient polynomials need testing per rank: \(P_{r,m}(t)=[u_1\cdots u_m]G_B(t)\), for \(0\le m<r\).

**Exact collision test.** Put \(d=\lfloor(r-1)/2\rfloor\). For all **5,029** coefficient polynomials, rational root brackets and integer sign evaluations certified that at the roots \(0>\alpha_1>\cdots>\alpha_d\) of \(\Delta_r\),
\[
(-1)^{j-1}P_{r,m}(\alpha_j)>0.
\]
These signs persist for \(G_k\): the \(u_i\) are nonnegative, the constant monomial has weight one, and the relaxation term vanishes at every \(\alpha_j\). Also \(rB\le e_{r-1}(s)\), since each partial transversal missing one leg has at most one balanced completion. The leading \(t\)-coefficient of \(rG_B-e_{r-1}(s)\Delta_r\) had strictly positive coefficients in every occurring \(u\)-monomial. Hence \(G_k\) has positive leading coefficient throughout the feasible interval. It has one root in each gap between successive \(\alpha_j\) and one to the left of \(\alpha_d\). This accounts for its full degree: **neither the discriminant nor the leading coefficient has a feasible real zero in \(k\)**, even before restricting to integers.

**Independent interior check.** For \(r=7,\ p=3,\ s=(2,2,2,2,3,3,3)\), there are \(B=144\) balanced transversals and
\[
G_k=(1146+61578t+229330t^2+53808t^3)
+k(1+114t+720t^2+272t^3).
\]
Relaxing the first \(72\) lexicographically, rebuilding all subset ranks from the columns, and solving \(QH^*=Z\) down the top column gave ascending coefficients
\[
(1218,\ 77094,\ 578584,\ 1078808,\ 578584,\ 77094,\ 1218).
\]
The polynomial is square-free, with Sturm variations \((6,0)\) at \((-\infty,0)\).

The proposed interior-collision mechanism is therefore ruled out through rank 100. This supports Conjecture 7.3 but does not settle higher ranks or other matroids.
