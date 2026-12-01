REPORT:

**H1 gives no counterexample in any rank \(3\le r\le160\).** For every prime \(p\) and every \(0\le b\le p^{r-1}\), the relaxed spike’s dual Chow polynomial has **\(r-1\) distinct negative zeros**. This includes all 305,976,821 requested triples with \(7\le r\le13\) and \(p\in\{2,3,5\}\).

The exact computation gives \(H^*_{r,p,b}=H^*_{r,p,0}+bA_r\). In the flat recursion, each relaxation replaces one \(U_{r-1,r}\) hyperplane by \(r\) Boolean facets, so only the number relaxed matters. For example, the rank-7 binary gamma polynomial is
\[
G_{7,2,b}(z)=384+20612z+75611z^2+17136z^3
+b(1+114z+720z^2+272z^3).
\]
Direct flag inversion on explicit matrix flats independently reproduced the pencil in 52 cases, including \(b=0,1,32,63,64\) for this example.

**Exact root certificate.** Let \(E_r=\gamma(A_r)\), \(d=\lfloor(r-1)/2\rfloor\), and expand the unrelaxed gamma polynomial as
\[
G_{r,p,0}(z)=\sum_{k=0}^{r-1}(p-1)^k Q_{r,k}(z).
\]
For every rank \(3\) through \(160\), the computation isolated all \(d\) zeros \(0>e_1>\cdots>e_d\) of \(E_r\) using dyadic rationals. Every coefficient row \(Q_{r,k}\) had positive leading coefficient and sign \((-1)^{i-1}\) at \(e_i\). These signs were certified by exact integer evaluation: alternating signs at both ends of successive isolating intervals force all \(d\) row zeros into the gaps and the far-left tail, leaving none inside the isolating intervals.

Consequently, even for **formal real parameters \(p\ge1,\ b\ge0\)**, the zeros of \(G_{r,p,b}=G_{r,p,0}+bE_r\) satisfy
\[
0>e_1>g_1(b)>e_2>g_2(b)>\cdots>e_d>g_d(b).
\]
Every gamma zero moves strictly toward zero as \(b\) increases, but cannot cross its Eulerian separator. Each gives two distinct negative reciprocal zeros of \(H^*\); for even \(r\), the remaining zero is \(-1\).

H1 therefore looks unpromising beyond the tested ranks as well: relaxation moves every gamma zero, but in ranks through 160 it cannot cause a collision even beyond the admissible relaxation interval. This supports Conjecture 7.3 without settling higher ranks or other matroids.
