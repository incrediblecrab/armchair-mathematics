REPORT:
No counterexample to (3) exists in either proposed layer-weighted Mycielski family. The proposed apex-deletion certificate **fails at \(r=3\)**, but a second induced subgraph closes the gap. This does not settle (3) for general graphs.

**Exact failure of the proposed certificate.** At \(r=3,\ z=3y\), the displayed quadratic is \(-2y^2\), not nonnegative. For a concrete example, take the ordinary Mycielski graph of \(K_3\) and replace each base vertex by one vertex, each shadow vertex by 10 independent twins, and the apex by 30 independent twins, retaining complete joins along the original edges. Then \(n=63,\ \omega=3\), and the squared target is \(1764\). Deleting the apex cell removes \(900\) edges, so its interlacing upper bound is at least \(1800\), even with exact knowledge of the remaining spectrum. **Retaining the apex and shadow cells instead** gives \(K_{30,30}\) and omits only \(63\) edges. Thus \(s^+(G)\le900+2(63)=1026<1764\).

**All weights, \(r\ge3\).** Write \(h=r-1,\ k=r/h,\ v=z/r\), and let \(x\) be the sum of the indexed layer sizes before the final layer of size \(y\), all measured per index. The squared target divided by \(h^2\) is \((x+y+v)^2\). The apex-deleted core is \(r\)-colorable by index. Between each pair of color classes there are at most \(B=(x+y)^2-y^2\) edges, since the final layer is independent. Negative-eigenvalue interlacing gives \(s^+(G)\le s^+(F)+2(m_G-m_F)\). Applying this first to the core with Ando–Lin, then to the apex–final-layer biclique, gives
\[
\frac{s^+(G)}{h^2}\le\min\{B+2k^2yv,\ kB+k^2yv\}.
\]
Since \(k\le3/2\), if \(x>y/4\), the first bound leaves normalized slack at least \((y-v)^2+2v(x-y/4)>0\). If \(x\le y/4\), then \(B\le9y^2/16\), and the second leaves at least \((v-y/8)^2+9y^2/64>0\). No root isolation is needed.

**The \(r=2\) cases.** A positive independent-cell blow-up of \(C_5\) has three positive roots \(u,v,w\) and two negative roots: its symmetric quotient is congruent to \(A(C_5)\), and all other eigenvalues are zero. The zero first and third traces give \((u+v+w)(m-s^+)=uvw>0\), so \(s^+<m\le n^2/4\).

For \(C_7\) row subgraphs, put \(t=\min a_i,\ X=n-7t\). Shortest-row deletion leaves a bipartite graph and removes at most \(2t^2+tX\) edges. Expanding the consecutive-row edge counts and applying Mantel to the residual weights \(a_i-t\) gives \(m\le7t^2+2tX+X^2/4\). Hence interlacing certifies
\[
n^2/4-s^+\ge tX/2+13t^2/4>0
\]
for nonempty rows, even with edges missing between consecutive rows. This works where the edge-count shortcut fails: unweighted \(C_7\) has \(s^+=4+2\alpha^2\), where \(\alpha>16/13\) is the positive root of \(\alpha^3+\alpha^2-2\alpha-1=0\). Thus \(s^+>1188/169>7=m\), yet shortest-row deletion gives \(s^+\le9<49/4\).
