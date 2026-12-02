REPORT:

**The triple-intersection switch cannot produce a counterexample.** Every graph in the proposed family satisfies \(R>\lambda_2+1\), even when the two cores use different batch patterns.

The exact search covered 168 size tuples and 1,456 batch counts. All-first uniquely minimized \(R\) at every tested tuple. The smallest tested gap occurred at \(k=256,\ b=1,\ (h_1,h_2,h_3)=(1,1,1)\). There \(\lambda_2+1=256\), and the gap is exactly
\[
\frac{253\cdot252}{255}+\frac{1518}{\sqrt{65535}}+\frac6{257}+\frac6{\sqrt{257}}-256
\in(0.350878172,\,0.350878173).
\]
The spectral threshold was strictly above \(k\) in 18 tuples, so checking only \(R>k\) would not suffice.

**Certificate for all parameters.** Put \(d=k-1\), \(H=h_1+h_2+h_3\), and let \(E_g\) be the gateway edges’ contribution to \(R\). First, \(R>k\). Indeed, write \(q_v=\sqrt{d/(d+t_v)}\) for each core vertex. The two bare cliques have index \(k\), and their internal edges lose at most \(\sum_v(1-q_v)\), since \(1-q_uq_v\le(1-q_u)+(1-q_v)\). Each attached vertex contributes more than its share of this loss:
\[
\frac{t_v}{\sqrt{4b(d+t_v)}}=(1-q_v)\frac{\sqrt{d+t_v}+\sqrt d}{\sqrt{4b}}>1-q_v
\qquad(t_v>0).
\]

To bound \(\theta=\lambda_2+1\), compress \(A+I\) to the codimension-one subspace where the gateway coordinates \(y\) sum to zero. Let \(s_j\) be their sum in gateway set \(j\), and \(B\) the incidence matrix from both cores to the gateways. Each column has \(2b\) ones per core, so \(By\) is orthogonal to both core constants. The batch intersections give
\[
\|By\|^2=2b\big[(s_1+s_2+s_3)^2+\textstyle\sum_j s_j^2\big]\le 2bH\|y\|^2.
\]
The core constants therefore decouple at eigenvalue \(k\). On their orthogonal complement the core block is zero and the gateway block is the identity. By Courant–Fischer, \(\theta\le\max(k,u)\), where \(u>1\) solves \(u(u-1)=2bH\).

Only \(u>k\) remains. Then \(H>2d\), since \(4b\le k\). There are \(4bH\) attachment edges, each with core degree at most \(d+H\), so
\[
E_g^2\ge\frac{4bH^2}{d+H}>\frac43u(u-1)\ge u^2,
\]
the last inequality using \(u>k\ge4\). Thus in this regime the gateway edges **alone** exceed the spectral threshold. This excludes the entire switched family, not the possibility of a counterexample elsewhere.
