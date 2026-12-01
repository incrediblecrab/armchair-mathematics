REPORT:

**Conjecture 4 is false.** Take \(n=d=6\), \(\sigma=1\), \(\tau=3/2\), and the dominance cover \(\lambda=(3,3)\succ\mu=(3,2,1)\). Write \(B_\eta(t)=P_\eta(x;t)/P_\eta(\mathbf1;t)\) and \(D(t)=B_\lambda(t)-B_\mu(t)\). The separating functional below gives
\[
h(B_{33}(3/2))=\frac{266476}{266475},\qquad
h(B_{321}(3/2))=\frac{37401}{37400},\qquad
\boxed{h(D(3/2))=-\frac{49}{2131800}<0.}
\]

**Certificate on the entire degree-six Schur semiring.** Define \(h\) by its values on the normalized Schurs \(b_\eta=s_\eta/s_\eta(\mathbf1_6)\):
\[
\begin{array}{c|rrrrrrrrrrr}
\eta&6&51&42&411&33&321&3111&222&2211&21111&111111\\ \hline
h(b_\eta)&8&4&2&2&1&1&1&1&1&1&0 .
\end{array}
\]
I enumerated every unordered product of normalized Schurs and Schur cover differences of total degree six. The exact margins were:

| Difference factors | Products | Zero margins | Least positive margin |
|---:|---:|---:|---:|
| 0 | 58 | 1 | \(35/36\) |
| 1 | 56 | 9 | \(1/400\) |
| 2 | 12 | 0 | \(11/525\) |
| 3 | 1 | 0 | \(6019/165375\) |

Thus \(A^{\mathsf T}h\ge0\) on all 127 columns. This suffices: every dominance difference telescopes into cover differences, and all generators are homogeneous, so taking the degree-six component retains only products of total degree six.

To reproduce the margins, expand each Schur by Jacobi–Trudi using \(h_k=\sum_{\rho\vdash k}p_\rho/z_\rho\), and normalize by setting every \(p_k=6\). For each product \(f\), the exact margin in the table is
\[
\sum_{\eta\vdash6}h(b_\eta)s_\eta(\mathbf1_6)
\sum_{\rho\vdash6}z_\rho\, [p_\rho]s_\eta\, [p_\rho]f .
\]
I independently checked the two target pairings at \(3/2\) by orthogonalizing each \(s_\eta\) against its strictly dominated Schurs with the scalar product (2.8), then dividing by its evaluation at \(\mathbf1_6\).

**First-order result.** The same \(h\) separates this cover for *every* \(1<t<2\). On both target supports, \(h(b_\eta)=1\) except at \(\eta=1^6\), where it is zero. In degree six the \(s_{1^6}\)-coefficient is obtained by setting every \(p_k=-1\); applying the Jack hook evaluation at dimensions \(-1\) and \(6\) gives
\[
h(D(t))=
\frac{7(t-2)(t-1)(t+2)(2t-1)}
{120(3t+1)(5t+1)(5t+2)(6t+1)}.
\]
In particular \(h(D(1))=0\) and \(h(D'(1))=-1/6720\), so \(6720h\) meets the requested slope normalization. For the other five proposed covers, the exact first-order separator system was infeasible; only the \((3,3)\succ(3,2,1)\) branch detected an exit.
