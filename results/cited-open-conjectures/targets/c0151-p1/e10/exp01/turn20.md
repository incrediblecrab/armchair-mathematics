REPORT:

**No counterexample found.** The stationarity-plus-rewiring test is promising but incomplete. Of the 2,894,521 nonmaximal \(K_4\)-free ten-cell graphs up to isomorphism, 659,633 remained after removing 3-colorable graphs, false twins, disconnected graphs, and joins. Exact certificates excluded **at least 645,906** of these as the positive-support core of a global maximizer with \(p=s^+/n^2>4/9\). The proper-support reduction uses the reported result for at most nine cells; it was not independently reproved here.

The final pass left **13,727** cores unexcluded, before accounting for overlap with separate fixed-core tests. None had 29 edges; six had 28 edges, and 11,216 had 23–25 edges. The separate test using both signs of every legal triangle-free replacement set certified 893 of 1,238 dense cores tested. Its exclusions are **not** added to the total above. For example, 28-edge core `12608878368396` survived both tests. Surviving a relaxation is not a spectral crossing.

**One checkable certificate using rewiring.** Decode an ID by putting edge \(ij\), \(0\le i<j<10\), at bit \(j(j-1)/2+i\). For core `6590421064352`, let
\[
f_I=9\mathbf1_{N(I)}-4\mathbf1-6\mathbf1_I
\]
for a nonempty independent set \(I\). A stationary crossing requires \(f_I^\top w>0\). Indeed, put \(H=W^{-1/2}S_+W^{-1/2}\) and \(X_{ij}=w_iw_jH_{ij}^2/p\). Then \(X\succeq0\) and \(X\mathbf1=w\). For \(s=w(I)\), \(t=w(N(I))\), and \(b=X(I,N(I))\), PSD gives \(b^2\le(s-b)(t-b)\), while row stationarity and Cauchy give \(ps^2\le bst\). Hence \(t^2\ge p(s+t)\). Since \(t\le1-s\) and \(p>4/9\), this implies \(s<1/3\) and \(9t>4+6s\).

Edge \(35\) is addable, so rewiring optimality gives \(H_{35}\le0\). Also \(H_{ii}\ge p/\rho(S)>2/3\). Applying \((2H-A)W(2H-A)=AWA\) to \(e_5-e_3\) therefore gives \(r^\top w>0\), where
\[
r_k=9(A_{5k}-A_{3k})^2-16\mathbf1_{\{3,5\}}(k).
\]
Use independent-set bitmasks \((672,512,70,8,2,16,1,128,256)\), with respective multipliers \((300,1120,297,56,1275,1205,658,658,967)\). Their weighted sum of \(f_I\), plus \(360r\), is exactly
\[
(-14,-8,-17,-20,-20,-8,-17,-5,-14,-5).
\]
Its dot product with positive \(w\) is negative, contradicting the required positive sum.

**Closest actual graph from the rewiring search:** the best certified lower value among seven integer-weight seeds, after scoring 88,145 legal neighborhoods, came from \(K_{334,334,334}\) with one edge deleted. It has \(n=1002\), \(m=334667\), and \(\omega=\chi=3\). Thus Ando–Lin gives the exact certificate
\[
(2n/3)^2-s^+\ \ge\ (2n/3)^2-\frac{4m}{3}
=\frac43>0.
\]
The near miss is on the conjectured side. The evidence favors (3), but neither the ten-cell exclusion hypothesis nor the general inequality was proved.
