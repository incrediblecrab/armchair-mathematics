REPORT:

**The proposed vector \(x\) is cyclic for \(W\).** Below is an exact Gram-matrix formula for polynomials \(p_m\) of degree \(<3^m\) and a proof that \(\|1-p_m(W)x\|\to0\). Thus this vector does not give a proper invariant subspace. Neither `answer_P` nor `answer_notP` is proved; the result concerns this one vector, not every nonzero vector for \(W\).

**Exact least-squares problem.** Write \(q_j=1/(j+1)\), \(\lambda_j=2^{-3^j}\), and \(V_s=\frac23\sum_{j\ge s}q_j^2\). At depth \(m\), let \(d=3^m\), let \(h(r)\) be the head sum on residue \(r<d\), and let \(t_m\) be the tail sum. Thus \(x(r,b)=h(r)+t_m(b)\) and \(\|t_m\|^2=V_m\).

Let \(G_m\) be the Gram matrix of \((1,t_m,W_m1,W_mt_m)\). To compute it, evaluate these functions at \(b+1\), where \(b\) has Haar distribution. The event that \(b\) starts with \(\ell\) twos followed by \(v\in\{0,1\}\) has probability \(3^{-\ell-1}\). Put
\[
s=m+\ell,\quad L=\sum_{i=m}^{s-1}q_i,\quad
A=L+(v-1)q_s,\quad B=-L+vq_s,\quad u=(-1)^v\lambda_s .
\]
On that event \(t_m(b)=A+R\) and \(t_m(b+1)=B+R\), with the *same* centered remainder \(R\) of variance \(V_{s+1}\). Consequently the exact matrix is
\[
G_m=\sum_{\ell\ge0}\sum_{v=0}^1 3^{-\ell-1}
       \bigl(aa^\mathsf T+V_{s+1}bb^\mathsf T\bigr),
\qquad
a=(1,B,u,uA)^\mathsf T,\quad b=(0,1,0,u)^\mathsf T.
\]

For each output residue \(r<d\), form the \(4\times d\) matrix \(C_r\) with column \(k\) given by
\[
(C_r)_k=
\begin{cases}
\dfrac{b_r}{b_{r-k}}(h(r-k),1,0,0)^\mathsf T,&k\le r,\\[6pt]
\dfrac{\beta_m b_r}{b_{d+r-k}}(0,0,h(d+r-k),1)^\mathsf T,&k>r .
\end{cases}
\]
Here \(b_i=\prod_{j<i}w(j)\) and \(\beta_m=b_{d-1}\) as in the log. The second row of cases crosses the head boundary once, accounting for exactly one \(W_m\). With \(e=(1,0,0,0)^\mathsf T\), this gives
\[
\rho_m^2=\min_z\frac1d\sum_{r<d}(e-C_rz)^*G_m(e-C_rz).
\]
In particular, an explicit sequence of polynomials is
\[
D_m=\frac1d\sum_{r<d} C_r^*G_m C_r,\qquad
g_m=\frac1d\sum_{r<d} C_r^*G_m e,\qquad
p_m(z)=\sum_{k<d}(D_m^{-1}g_m)_kz^k.
\]
The inverse exists: for any nonzero polynomial \(p(z)=z^k q(z)\) with \(q(0)\ne0\), \(q(W)\) is invertible by quasinilpotence and \(W^k\) is injective. Hence \(p(W)x\ne0\).

**Why the residuals tend to zero.** The key is to represent the head sum *exactly* by a bounded operator in the norm-closed unital polynomial algebra of \(W\), then use its exponential rather than try to bound its inverse.

Set \(X_j=W^{3^j}/(\beta_j\lambda_j)\). On digit \(j\) and its tail this acts by
\[
(v_0,v_1,v_2)\longmapsto(\varepsilon_j X_{j+1}v_2,v_0,-v_1),
\qquad \varepsilon_j=2^{-2\cdot3^j},
\]
leaving earlier digits alone. Let \(N_j\) be the same map with the first output set to zero. Thus \(\|X_j-N_j\|\le\varepsilon_j\), and \(N_j\) acts on just one digit.

Use the rational function
\[
f(z)=\frac{-1-z^2}{1+z-z^2}.
\]
For \(e_0\) the indicator that digit \(j\) is zero, \(X_je_0=e_1\) and \(X_j^2e_0=-e_2\). Therefore \((I+X_j-X_j^2)e_0=1\) and
\[
f(X_j)1=-e_0+e_2=a_j-1
\]
where \(a_j\) here denotes the digit. The denominator inverse belongs to the closed polynomial algebra by the Neumann series, since \(X_j-X_j^2\) is quasinilpotent. Moreover, for an absolute \(C\),
\[
\|f(X_j)\|\le C,\qquad \|f(X_j)-f(N_j)\|\le C\varepsilon_j.
\]
Indeed \((I+N_j-N_j^2)^{-1}=I-N_j+2N_j^2\) is uniformly bounded, and the two denominators differ by at most \(3\varepsilon_j\). The inverse perturbation estimate applies for all sufficiently large \(j\); enlarging \(C\) covers the finitely many remaining indices.

Write
\[
B_M=\sum_{j<M}q_j f(X_j),\qquad
P_M(t)=e^{tB_M},\qquad F_j(t)=e^{tq_j f(N_j)} .
\]
We have \(B_M1=x-t_M\). To control \(P_M\), first consider a single digit with constant vector \(\xi=(1,1,1)\) in the uniform probability norm. Since \(f(N)=-I+N-3N^2\),
\[
\psi(u):=\|e^{u f(N)}\xi\|
 =e^{-u}\left(\frac{1+(1+u)^2+(1+2u-u^2/2)^2}{3}\right)^{1/2}.
\]
In particular,
\[
\log\psi(u)\le C u^2\quad(u\ge0),\qquad
\log\psi(u)\le -u+2\log u+C\quad(u\ge1).
\]
The first bound near zero uses \(\psi(0)=1,\ \psi'(0)=0\); the second follows directly from the displayed polynomial.

The following estimate retains control of all wraps. For \(0\le J\le M\), \(t\ge0\), and any \(y\) depending only on digits of index \(\ge M\),
\[
\left\|P_M(t)y-P_J(t)\prod_{J\le i<M}F_i(t)y\right\|
 \le C e^{Ct^2-c3^J}\|y\|. \tag{1}
\]
To see this, order the factors by increasing index from left to right. The exact factors commute. Telescope, with exact factors to the left of the replaced factor and one-digit factors to the right. Writing \(H_j=\sum_{i<j}q_i\), the left product has norm at most \(e^{CtH_j}\). The difference at \(j\) has norm at most \(Ctq_j\varepsilon_j e^{Ctq_j}\) by the exponential difference formula. The right product applied to \(y\) has norm exactly \(\|y\|\prod_{j<i<M}\psi(tq_i)\), at most \(e^{Ct^2}\|y\|\) since \(\sum q_i^2<\infty\). Finally \(CtH_{j+1}\le t^2+C' H_{j+1}^2\), and
\[
\sum_{j\ge J}\varepsilon_j e^{C'H_{j+1}^2}\le C e^{-c3^J}
\]
because \(H_{j+1}=O(\log(j+2))\). This proves (1). Taking \(J=0\) also gives \(\|P_M(t)y\|\le C e^{Ct^2}\|y\|\) on these tail vectors.

Now take integer \(t=n\to\infty\), \(M\ge n\), and \(J=\lceil3\log_3(n+2)\rceil\). The error in (1) goes to zero uniformly in \(M\). For \(y=1\), the log norm of the approximating term is at most
\[
CnH_J+\sum_{j=J}^{M-1}\log\psi(nq_j)
 \le CnH_J-n(H_n-H_J)+O(n).
\]
Indeed, for \(J\le j<n\) use the large-\(u\) bound and \(\sum_{i=1}^n\log(n/i)\le n\); for \(j\ge n\) use \(n^2\sum_{j\ge n}q_j^2\le n\). Since \(H_J=O(\log\log n)\) whereas \(H_n\ge\log n\), it follows that
\[
\sup_{M\ge n}\|P_M(n)1\|\longrightarrow0.
\]

Finally take \(M=\lceil e^{n^3}\rceil\). The operator \(S_n=-\int_0^n P_M(t)\,dt\) belongs to the closed polynomial algebra of \(W\). Integrating \(P_M'(t)1=P_M(t)(x-t_M)\) yields
\[
\|1-S_nx\|
 \le \|P_M(n)1\|+Cn e^{Cn^2}\|t_M\|
 \le \|P_M(n)1\|+Cn e^{Cn^2}\sqrt{2/(3M)}
 \longrightarrow0.
\]
Thus \(1\in K_W(x)\). Since the degree cutoffs \(3^m-1\) exhaust all polynomials, the explicit Gram minimizers above satisfy \(\|1-p_m(W)x\|=\rho_m\to0\). Cyclicity of \(1\) gives \(K_W(x)=H\). The estimate relies on this vector’s centered, independent digit tail; it does not establish cyclicity for arbitrary mixed vectors.
