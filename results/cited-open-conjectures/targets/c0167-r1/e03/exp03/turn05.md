REPORT:

The crossed-matching hypothesis is ruled out. For **every** connected half \(H\) and nonempty matching \(F\subseteq E(H)\), the proposed construction satisfies the strict inequality \(R>\lambda_2+1\). This covers both requested families at every parameter, but does not settle the conjecture for other graphs.

**Exact certificate.** Write \(N=|V(H)|\), \(E=A_H+A_F\), and \(O=A_H-A_F\). The full adjacency spectrum is the union of the two block spectra. Put \(L=\rho(E)=\lambda_1\) and \(t=\lambda_2\). Then
\[
2m=\|E\|_F^2+\|O\|_F^2.
\]
It suffices to prove \(m>L(t+1)\), since the paper gives \(LR\ge m\).

**If \(t=\rho(O)\):** The endpoints of a marked edge give a principal \(I_2\) in \(O+I\). By interlacing, its second eigenvalue is at least \(1\), so
\[
(t+1)^2\le \|O+I\|_F^2-1=\|O\|_F^2+N-1.
\]
For the even block, take a positive unit Perron vector \(x\), and put \(q_i=\sum_j E_{ij}^2\), \(p_i=\sum_{j\sim_H i}x_j^2\), and \(d_i=d_H(i)\). Cauchy–Schwarz gives \(L^2x_i^2\le q_i p_i\). Since \(1-p_i\ge x_i^2\) and \(q_i\ge1\),
\[
\|E\|_F^2-L^2
\ge \sum_i q_i(1-p_i)
\ge N-1+\sum_i(q_i-d_i)x_i^2>N-1.
\]
Strictness comes from the doubled marked edges. Adding the two bounds gives \(2m>L^2+(t+1)^2\ge2L(t+1)\).

**If \(t=\lambda_2(E)\):** The matching property gives \(\|E-O\|_2=2\), hence \(\rho(O)\ge L-2\ge0\). A doubled edge gives \(\lambda_{\min}(E)\le-2\); a surviving edge gives \(\lambda_{\min}(O)\le-1\). Such an edge exists unless \(H=K_2\), which yields \(C_4\) and is already covered by the odd case. Counting these three eigenvalues separately from \(L,t\) gives
\[
2m-L^2-t^2\ge (L-2)^2+4+1=2L+(L-3)^2.
\]
Thus \(2m-2L(t+1)\ge(L-t)^2+(L-3)^2>0\), since the full graph is connected.

**Trend.** Exact quotient-root isolation and edge-weight bounds also gave positive gaps on all 35 tested tuples with \(2c+\max(a,b)<8\) and all 10 gateway tuples with \(k\le4\). The near-clique slices do approach equality: writing \(G=R-\lambda_2-1\) and \(N\) for the half order, the exact expansions are
\[
G=\frac4N-\frac{13}{2N^2}+O(N^{-3})\quad(a=b=1),\qquad
G=\frac8N-\frac{17}{N^2}+O(N^{-3})\quad(s=k-1,\ t=k).
\]
Both approach zero from above; neither yields a counterexample.
