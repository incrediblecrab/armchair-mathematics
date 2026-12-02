REPORT:

No counterexample. The independent-\(Y\) facet hypothesis held on every chamber of three exhaustively enumerated valued pairs. More strongly, for the commuting finite-Dynkin pairs in the question, the argument gives a separate invariant at **each symmetrizer level** \(d\):
\[
\#\{\text{red mutations at vertices with }d_i=d\}
=h_\Gamma\,\#\{i:d_i=d\}.
\]
Summing gives Chin’s \(h_\Gamma n\) over the designated \(h_\Gamma+h_\Delta\) rounds.

| Pair | Strict independent-\(Y\) chambers | Shared facets | Red subtotals by increasing \(d\) |
|---|---:|---:|---|
| \(B_2\times G_2\) | 360 | 880 | \((4,4,4,4)\) at \(d=(1,2,3,6)\) |
| \(G_2\times A_2\) | 177 | 414 | \((12,12)\) at \(d=(1,3)\) |
| \(B_2\times B_2\) | 140 | 320 | \((4,8,4)\) at \(d=(1,2,4)\) |

All 1,614 facets exchanged exactly two red gains for two red losses at a single level. Another 1,011 exact facet crossings in the rank-5, rank-9, and rank-17 nonproduct examples had the same behavior. Individual vertices need not balance: one rank-5 crossing transferred two reds from vertex 4 to vertex 1, both at \(d=3\). The argument below requires balance, not that there are always exactly two gains.

**Independent seed period.** Write \(h=h_\Gamma,\ h'=h_\Delta\). The commuting transposed adjacency matrices have a common positive Perron vector \(v\), obtained from their sum on each connected component. Start the independent max-log-\(Y\) state at \(v\). During a positive run, the active entries are \(v_k a_j\), where \(a_{-1}=-1,\ a_0=1\) and
\[
a_{j+1}=2\cos(\pi/h)a_j-a_{j-1},\qquad
a_j=\frac{\sin((2j+1)\pi/(2h))}{\sin(\pi/(2h))}.
\]
Thus \(a_0,\ldots,a_{h-1}>0\) and \((a_{h-1},a_h)=(1,-1)\). Negating the same calculation with \(h'\) gives exactly \(h'\) negative half-steps. The run repeats without ties.

Return of this **one vector** would not certify a seed period. For the full branch matrix, let \(A\) be the active direction’s transposed adjacency and \(K_A=U_{h_A-2}(A/2)\), with \(U_j\) the Chebyshev polynomial of the second kind. The active-side vector recurrence \(b_{j+1}=Ab_j-b_{j-1}\) gives the entire \(h_A\)-half-step map as \(-K_A\), on either starting parity, since \(U_{h_A-1}(A/2)=0\). This polynomial identity and \(K_A^2=I\) were checked symbolically for all classical ranks and by exact polynomial reduction for every exceptional type. The two \(K\)’s commute. In the **min** principal-coefficient convention the two directions are exchanged; sign coherence lets evaluation at \(v>0\) determine the principal coefficient branch at every mutation. Hence the full principal matrix returns to \(I\) by \((K_\Gamma K_\Delta)^2=I\), and the exchange matrix returns by recurrence. The tropical seed-periodicity theorem therefore gives a period for **independent** \(Y\)-variables, not just for the \(T\)-gap image.

**Why a facet cannot change the count.** On the \(T\)-gap image the active max-log coordinate is \(u_k=((\Gamma-\Delta)^\top x)_k\): positive means red in both black and white half-steps. Thus red is the \(Y_k\to\infty\) endpoint of \(L(Y_k/(1+Y_k))\). The weighted cluster dilogarithm identity for a seed period makes \(\sum_{\rm red}1/d_k\) constant on strict independent-\(Y\) chambers, using the convention that \(DB\) is skew-symmetric.

Write an active linear form as a column \(c_k\) of the chamber matrix \(C\). Every mutation factor \(E\) and its conjugate \(DED^{-1}\) are integral unimodular, since \(d_kb_{kj}/d_j=-b_{jk}\). Consequently \(c_k\) is primitive and \(\gcd(Dc_k)=d_k\). Every form changing sign across a facet vanishes on that facet, so all changing forms equal its primitive normal up to sign. Their \(d_k\)’s therefore agree. Weighted balance is then unweighted balance at that level. Crossing facets connects the full-dimensional chambers, and every tie-free \(T\)-labeling restricts from one of them.

**Parity of the reference count.** The two positive runs each have \(h\) half-steps. If \(h\) is even, each run uses both sides equally; if \(h\) is odd and \(h'\) even, the runs start on opposite sides. If both are odd, they start on the *same* side, but every odd-Coxeter-number \(\Gamma\)-component is an \(A_{2a}\) path. Its consecutive vertices pair black with white at the same \(d\), so the two sides have equal size at every level. This gives the stated subtotal in all cases, without assuming the Perron reference itself comes from a \(T\)-labeling.
