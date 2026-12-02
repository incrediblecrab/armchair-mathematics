REPORT:

Neither paired-star line-graph proposal gives a counterexample. For groups on at least three vertices, the gap \(G=R-(\lambda_2+1)\) has **sharp infimum \(3/2\) for clique groups and \(2/3\) for star groups**. Neither infimum is attained. The exact computation covers all admissible parameters, not just the 13,963 cases scanned in each branch.

Write \(t=d\) for \(K_{d+1}\), \(t=s\) for \(K_{1,s}\), and let \(h\ge1\) be the number of copies per side. There are \(z=k-1-h(t+1)\ge0\) isolates per side. Let \(S\) be the sum of degrees in one group, \(p\) the line-graph degree of each added edge, and \(C\) the contribution to \(R\) from adjacencies between added edges. Exact edge counting gives
\[
(S,p,C)=
\begin{cases}
(t(t+1),\,2t,\,h(t^2-1)/2),&\text{clique},\\
(2t,\,t+1,\,ht(t-1)/(t+1)),&\text{star}.
\end{cases}
\]

**Exact sign certificate.** Let \(B\le R\) replace each weight \(1/\sqrt{ab}\) by \(2/(a+b)\). For \(x=q-k\), clearing the given resolvent yields
\[
P(q)=\bigl(x^2+(k+1)x+1\bigr)(q-p)-2hS.
\]
Above the pole \(p\), \(P(q)>0\) means \(q>\lambda_2+1\). The following rational separators all satisfy both \(q>p\) and \(P(q)>0\):

| Groups | Separator \(q\) | Certified comparison |
|---|---|---|
| Common single-edge case \(t=1\), or cliques with \(t=2\) | \(k+2hS/(2k+1)\) | \(B>q+C\) |
| Stars, all \(t\ge2\) | \(k+8ht/[5(k-1)]\) | \(B>q+C\) |
| Cliques, all \(t\ge3\) | \(k+C-3/2\) | \(B>k+C=q+3/2\) |

To reproduce the comparisons, let \(c_r\) count the vertices of degree \(r\) in one group. The spoke classes \((a_i,m_i)\), listing line degree and multiplicity on one side, are \((k,1),(k-1,z)\), and \((k-1+r,hc_r)\). Then
\[
B-C=\frac1k+\sum_i\frac{m_i(m_i-1)}{a_i}
+\sum_{j<i}\frac{4m_im_j}{a_i+a_j}
+\sum_r\frac{4hc_rr}{k-1+r+p}.
\]
After substituting \(k=1+h(t+1)+z\) and clearing positive denominators, the numerators of \(q-p\) and \(P(q)\) have positive constant and no negative coefficients in \(h-1,z\) and the free parameter \(t-2\) (stars) or \(t-3\) (cliques). The same coefficient test certifies \(B-C-q>0\) in the first two rows. In the last row, bounding the spoke-clique terms by their tangent at degree \(k-1\) gives
\[
(k-1)(B-C-k)\ \ge\ -\frac1k+\frac{3hS(k-1-t)}{k-1+3t}>0.
\]

**Sharpness.** Use just one three-vertex group per side: \(h=1,t=2\), with the other \(k-4\) private leaves isolated in \(F\). Expanding the exact edge sum and root equation gives
\[
G=
\begin{cases}
\frac32+6/\sqrt{k}-5/k+O(k^{-3/2}),&F\text{ contains one }K_3,\\
\frac23+8/\sqrt{3k}-3/k+O(k^{-3/2}),&F\text{ contains one }K_{1,2}.
\end{cases}
\]
Thus concentrating the added edges in stars does reduce the limiting gap, but groups larger than a single edge cannot even approach equality. This hypothesis is ruled out; the conjecture for general graphs remains open.
