REPORT:

The six-edge search cannot produce a counterexample. At \(n=2,4,6,8\), the fractional and integer covering optima are both exactly \(n^2/2\). The dual certificate also rules out a saving with **arbitrary Borel bases along the six edges of any tetrahedron**, without a grid restriction. This does not settle `answer_P` or `answer_notP`.

| \(n\) | Full-dimensional cells | Tiles | Exact optimum |
|---:|---:|---:|---:|
| 2 | 12 | 24 | 2 |
| 4 | 104 | 96 | 8 |
| 6 | 356 | 216 | 18 |
| 8 | 848 | 384 | 32 |

**Certificate.** On the barycentric simplex \(\Delta=\{\lambda_i\ge0:\sum_{i=0}^3\lambda_i=1\}\), let \(d\lambda\) be Lebesgue measure in any three barycentric coordinates. Changing the omitted coordinate has absolute Jacobian one. Set
\[
O=\{\max_i\lambda_i\le 1/2\},\qquad d\mu=(1+\mathbf1_O)\,d\lambda.
\]
The simplex has coordinate volume \(1/6\). Its four corners outside \(O\) each have \(1/8\) of that volume, by dilation by \(1/2\). Thus \(O\) has volume \(1/12\) and \(\mu(\Delta)=1/4\).

Every two-coordinate marginal of \(\mu\) has density at most one. Indeed, fix the retained coordinates \(a,b\), and put \(t=1-a-b\). The other coordinates are \(c,t-c\) for \(0\le c\le t\). If \(\max(a,b)\le1/2\), the part of this interval in \(O\) runs from \(\max(0,t-1/2)\) to \(\min(t,1/2)\), of length \(\min(t,1-t)\). Otherwise it is empty. The marginal density is therefore
\[
t+\mathbf1_{\max(a,b)\le1/2}\min(t,1-t)\le1.
\]

For projection along an edge \(e\), its endpoints project to the same point, so the two barycentric coordinates opposite \(e\) parameterize the shadow affinely. Their coordinate triangle has area \(1/2\); hence the area Jacobian is \(2A_e\), where \(A_e\) is the edge shadow area. A cylinder along \(e\) with base area \(b\) consequently captures at most \(b/(2A_e)\) of \(\mu\). Subadditivity for any such cover gives
\[
\frac14\le\sum_i\frac{b_i}{2A_{e_i}},
\qquad\text{hence}\qquad
\sum_i b_i\ge\frac12 A_{\min}(K).
\]

**Exact grid dual.** Give each open arrangement cell \(C\) weight \(w_C=2n^2\mu(C)\). Each tile has coordinate area \(1/(2n^2)\), so its dual load is at most one by the marginal bound. Cell boundaries are null, so the dual objective is \(n^2/2\). Explicitly, for even \(n\), writing \(k_i=\lfloor n\lambda_i\rfloor\) on the cell and \(r=n-\sum_i k_i\), the rational weights checked by integer arithmetic were
\[
w_C=\frac{(1+\mathbf1_{\max_i k_i<n/2})(1+\mathbf1_{r\ne2})}{6n}.
\]
A matching binary cover selects the tiles in \(a+b\le1/2\) for each of the complementary coordinate pairs \((0,1)\) and \((2,3)\). This takes \((n/2)^2\) tiles per pair and covers every boundary point as well: the two pair sums add to one, and the tiles are closed.

Thus no binary search below the reported optima was needed. The obstruction is specific to edge axes: the marginal calculation controls projections that retain a pair of barycentric coordinates, not projections in arbitrary directions.
