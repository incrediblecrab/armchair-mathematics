REPORT:

Neither `answer_P` nor `answer_notP` is proved. I obtained an obstruction to both polynomial tests: there is a single injective, dense-range, quasinilpotent \(T\) and unit vector \(u\) for which **every** minimal-vector weak-limit pair has strictly positive mixed moments in every degree, for every \(0<\varepsilon<1\). For one choice of \(\varepsilon\), every \(r\times r\) leading Hankel matrix has rank exactly \(r\). On the same operator, \(\|Tp(T)\|_{\rm ess}=\|Tp(T)\|\) for every polynomial \(p\). These are arguments, not Lean-verified lemmas.

**Exact polynomial test.** For any quasinilpotent \(T\), a nonzero polynomial annihilates the mixed moments \(m_k=\langle e,T^kx\rangle\) if and only if \(m_k\) is eventually zero. Indeed, suppose \(\sum_i c_i m_{k+i}=0\) for all \(k\), and let \(s\) be the least index with \(c_s\ne0\). Choose \(t>0\) so small that \(\eta=\sum_{j>0}|c_{s+j}/c_s|t^j<1\). Then
\[
S=\sup_{k\ge0}|m_{s+k}|t^{-k}<\infty
\]
by quasinilpotence. Solving the recurrence for \(m_{s+k}\) gives \(S\le\eta S\), so \(S=0\). Conversely, if \(m_{s+k}=0\) for every \(k\), take \(q(z)=z^s\). Thus allowing arbitrary polynomial coefficients does not improve on a monomial for this exact test.

**Construction.** Let \(\Omega\) carry independent fair bits \(b_1,b_2,\ldots\), and put \(H=\ell^2(\mathbb Z;L^2(\Omega;\mathbb C))\), using the countable product probability space. Write
\[
a_j=16^{-j^2},\qquad g(n)=\min\{i\ge n:b_i=1\},\qquad q_0=1,\quad q_n=a_na_{g(n)}.
\]
Almost surely all \(g(n)\) are finite. Define the forward shift \((Tv)_{i+1}=w_i v_i\) by
\[
w_{-n}=q_n/q_{n-1}\quad(n\ge1),\qquad w_j=a_{j+1}/a_j\quad(j\ge0).
\]
Since \(g\) is nondecreasing, \(w_{-n}\le a_n/a_{n-1}\). In any block of \(m\) weights, at least \(\lceil m/2\rceil\) consecutive weights lie on one side of zero. Their product is at most \(a_{\lceil m/2\rceil}\), by the ratio bounds; all remaining weights are at most one. Hence \(\|T^m\|\le a_{\lceil m/2\rceil}\). All weights are positive almost everywhere, so both \(T\) and \(T^*\) are injective, and \(T\) has dense range.

Take the constant coordinate functions \(u_j=(\sqrt3/2)2^{-j}\) for \(j\ge0\) and zero otherwise. Then \(\|u\|=1\). Put \(B_n=T^n(T^n)^*\). At a fixed site \(j\ge0\), for \(n>j\), \(B_n\) multiplies by
\[
b_{n,j}=(a_jq_{n-j})^2.
\]
Writing \(D_i=g(i)-i\), we have \(\Pr(D_i=d)=2^{-d-1}\). On \(D_{n-j}=d\),
\[
b_{n,j}/a_n^4=16^{(8j-4d)n-4j^2-2(d-j)^2}.
\]
Thus for \(v_n(t)=t a_n^4(B_n+t a_n^4 I)^{-1}u\), the coordinate multiplier \(v_n(t)_j/u_j\), evaluated at fixed \(d\), tends to
\[
G_{j,t}(d)=
\begin{cases}
0&d<2j,\\
t/(16^{-6j^2}+t)&d=2j,\\
1&d>2j.
\end{cases}
\]
The weak limit at site \(j\) is the constant \(u_j\mathbb E G_{j,t}(D)\): each fixed finite-bit test function is independent of \(D_{n-j}\) for large \(n\), and those tests are dense. Dominated convergence over \(d\) and \(j\) also gives
\[
\|v_n(t)\|^2\longrightarrow L(t)=\sum_{j\ge0}u_j^2\,\mathbb E[G_{j,t}(D)^2].
\]

**Full Hankel rank.** Choose \(\varepsilon=\sqrt{L(1)}\). The term \(j=d=0\) shows \(0<L(1)<1\) and makes \(L(t)\) strictly increasing. Let \(\lambda_n\) be the unique parameter for which \(e_n=\lambda_n(B_n+\lambda_n I)^{-1}u\) has norm \(\varepsilon\); the norm increases continuously from zero to one because the coordinate multipliers of \(B_n\) are strictly positive. Testing at fixed \(t<1\) and \(t>1\) gives \(\lambda_n/a_n^4\to1\). This substitution does not change the weak limit, since for \(b\ge0,\alpha>0\),
\[
\left|\frac{\alpha}{b+\alpha}-\frac1{b+1}\right|\le|\alpha-1|.
\]
Consequently \(e_n\rightharpoonup e\) and \(x_n=u-e_{n-1}\rightharpoonup x=u-e\), with
\[
e_j=u_j\mu_j,\qquad
\mu_j=2^{-(2j+1)}\left(1+\frac1{1+16^{-6j^2}}\right).
\]
In particular \(\mu_0=3/4\) and \((3/4)4^{-j}\le\mu_j\le4^{-j}\).

These are actual minimal-vector residuals. For \(y_n=(T^n)^*(B_n+\lambda_n I)^{-1}u\), one has \(T^ny_n=u-e_n\) and \((T^n)^*e_n=\lambda_n y_n\). Expanding \(\|T^nz-u\|^2\le\varepsilon^2\) gives \(2\lambda_n\operatorname{Re}\langle z-y_n,y_n\rangle\ge\|T^n(z-y_n)\|^2\), proving unique minimality. Moreover \(\|y_n\|^2\le1/(4\lambda_n)\) by \(b/(b+\lambda_n)^2\le1/(4\lambda_n)\). Site zero on the event \(D_n=0\) gives the lower bound \(u_0^2a_n^4/[2(a_n^4+\lambda_n)^2]\). Thus \(\|y_n\|\asymp a_n^{-2}\), and \(\|y_{n-1}\|/\|y_n\|\to0\). For every \(k\ge1\) the diagonal moments really do vanish: their absolute values are at most \(\lambda_n\|y_n\|\|T^{k-1}\|\|y_{n-1}\|\), since \(T^kx_n=T^nT^{k-1}y_{n-1}\).

In contrast, put \(h_k=8^{-k}16^{-k^2}\). The weak-limit moments satisfy
\[
m_k=\sum_{j\ge0}u_{j+k}\mu_{j+k}\frac{a_{j+k}}{a_j}u_j(1-\mu_j),
\qquad
\frac9{64}h_k\le m_k\le\frac45h_k .
\]
The lower bound retains just \(j=0\); the upper bound uses \(\mu_{j+k}\le4^{-(j+k)}\) and \((3/4)\sum_{j\ge0}16^{-j}=4/5\).

In fact **every shifted square Hankel block** \((m_{s+i+j})_{0\le i,j<r}\) is nonsingular. Reverse its columns and set \(K=s+r-1\). Since
\[
h_{K+d}/h_K=(8^{-1}16^{-2K})^d16^{-d^2},
\]
positive row and column scalings remove \(h_K\) and the geometric factor for \(d=i-j\). Each resulting diagonal entry is at least \(9/64\), whereas each off-diagonal row sum is at most
\[
\frac45\,2\sum_{d\ge1}16^{-d^2}\le\frac8{75}<\frac9{64}.
\]
Strict diagonal dominance proves the rank assertion for all sizes, without numerical determinant tests.

**Changing the tolerance does not restore polynomial annihilation.** For arbitrary \(0<\varepsilon<1\), choose an integer \(h>0\) with \(2^{-h}<\varepsilon^2\). Test the residual at \(\lambda_n^-=a_n^4\,16^{-4hn}\). The same exponent calculation moves the threshold from \(2j\) to \(2j+h\). The limiting squared norm is at most \(\sum_j u_j^2\Pr(D\ge2j+h)\le2^{-h}\), so eventually \(\lambda_n\ge\lambda_n^-\). Every weak limit \(e\) of the actual residuals therefore has
\[
e_j\ge u_j\Pr(D>2j+h)>0\qquad(j\ge0).
\]
Its coordinates are constants by the same finite-bit independence argument, which holds for any deterministic parameters \(\lambda_n\). Every corresponding weak limit \(x\) of \(u-e_{n-1}\) likewise has nonnegative constant coordinates and satisfies \(\|u-x\|\le\varepsilon<1\). Choose \(J\) with \(x_J>0\). Then \(m_k\ge e_{J+k}(a_{J+k}/a_J)x_J>0\) for every \(k\). The exact polynomial test above rules out every nonzero annihilating polynomial.

**Essential-norm test.** The proposed centered bound is valid. Whenever \(\langle e_n,Ax_n\rangle\to0\) along the joint weak subsequence, expand around \(e,x\). The two cross terms tend to zero. A compact \(C\) sends \(x_n-x\) to zero in norm, so Cauchy–Schwarz on the remaining term with \(A-C\), followed by the infimum over \(C\), gives
\[
|\langle e,Ax\rangle|
\le\sqrt{\varepsilon^2-\|e\|^2}\,
   \sqrt{\varepsilon^2-\|u-x\|^2}\,\|A\|_{\rm ess}.
\]
Here the factors follow by expanding the squared centered norms. Positive-degree diagonal moment vanishing supplies the hypothesis for \(A=Tp(T)\); it need not supply it for \(A=I\).

For this \(T\), however, let \(U_i\) multiply every site by \((-1)^{b_i}\). These unitaries commute with \(T\), and \(U_iF\rightharpoonup0\) for every \(F\), by density of finitely supported finite-bit tests. Thus for every polynomial \(A=Tp(T)\), compact \(C\), and unit \(F\),
\[
\|A-C\|\ge\lim_i\|(A-C)U_iF\|=\|AF\|.
\]
Hence \(\|A\|_{\rm ess}=\|A\|\). An essential-norm-null sequence of the specified form sends \(x\) to zero **in norm**, precluding the proposed nonzero weak limit.

This rules out both tests as automatic consequences of the minimal-vector estimates for an arbitrary starting \(u\). It does not rule out choosing \(u\) using additional information about \(T\). Indeed, the nonnegative-site subspace here is already proper, closed, and invariant, and contains the chosen \(u\); full mixed-moment Hankel rank is not evidence that \(x\) is cyclic.
