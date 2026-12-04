REPORT: The bilateral polynomial-trajectory hypothesis implies a nontrivial closed invariant subspace. In the singleton-support case, growth of degree \(d\) suffices to make the power \(d+1\) work, rather than \(d+3\). This is an analytic proof of the conditional result; neither `answer_P` nor `answer_notP` was proved in Lean.

Write \(a_n=f_0(u_n)\) for \(n\in\mathbb Z\). The identity
\[
f_{m+1}(u_n)=f_m(Tu_n)=f_m(u_{n+1})
\]
gives \(f_m(u_n)=a_{m+n}\) for all integers \(m,n\), without assuming \(T\) invertible. For a smooth circle function \(h\), use the convention \(h(z)=\sum_n\widehat h(n)z^n\) and set
\[
X(h)=\sum_n\widehat h(n)u_n,\qquad
F(h)=\sum_n\widehat h(n)f_n,\qquad
L(h)=\sum_n\widehat h(n)a_n .
\]
These sums converge absolutely in \(H,H^*,\mathbb C\), respectively, by rapid Fourier decay and the two polynomial bounds. In particular \(f_0(X(h))=F(h)(u_0)=L(h)\). For every \(k\ge0\), absolute convergence permits regrouping by \(k+m+n\), giving
\[
F(g)(T^kX(h))
=\sum_{m,n}\widehat g(m)\widehat h(n)a_{k+m+n}
=L(z^kgh).
\]
Thus it suffices to find \(x\ne0\) and \(f\ne0\) with \(f(T^kx)=0\) for all \(k\ge0\): then \(\bigcap_{k\ge0}\ker(f\circ T^k)\) is closed and invariant, contains \(x\), and is proper because it lies in \(\ker f\).

Choose an integer \(d\ge0\) with \(|a_n|\le C(1+|n|)^d\). Integration by parts \(d+2\) times bounds \(|L(h)|\) by a constant times \(\|h\|_{C^{d+2}}\), so \(L\) is a distribution. It vanishes on every smooth function supported off \(\operatorname{supp}L\): a finite smooth partition of unity on the function’s support reduces this to the definition of distributional support. If the support is empty, \(a_k=L(z^k)=0\) for every \(k\ge0\), so use \(x=u_0,f=f_0\). If it contains two distinct points, take disjoint arc neighborhoods of them. By definition of support there are smooth \(h,g\) supported in the respective arcs with \(L(h),L(g)\ne0\). Hence \(X(h)\ne0\) and \(F(g)\ne0\), but \(hg=0\), so the pairing identity supplies all the required zeros.

**Singleton support.** Suppose \(\operatorname{supp}L=\{\lambda\}\). Fix \(k\ge0\) and put \(q(z)=z^k(z-\lambda)^{d+1}\). In the coordinate \(z=\lambda e^{it}\), multiply \(q\) by a smooth cutoff \(\chi(t/\varepsilon)\), where \(\chi\) is supported in \((-1,1)\) and equals one near zero. Call the product \(\psi_\varepsilon\). Then \(L(q)=L(\psi_\varepsilon)\), since their difference vanishes near \(\lambda\).

Put \(r=d+2\). The zero of order \(r-1\) gives \(\|\psi_\varepsilon\|_1=O_k(\varepsilon^r)\). Also \(\|\psi_\varepsilon^{(r)}\|_1=O_k(1)\): on \(|t|\le\varepsilon\), each Leibniz term with \(j\le r-1\) derivatives on \(q\) is \(O_k(\varepsilon^{r-1-j}\varepsilon^{-(r-j)})=O_k(\varepsilon^{-1})\); the term with all \(r\) derivatives on \(q\) is bounded. The support has length at most \(2\varepsilon\). Integrating by parts therefore gives \(|\widehat\psi_\varepsilon(n)|=O_k(|n|^{-r})\) for \(n\ne0\), in addition to the uniform \(O_k(\varepsilon^r)\) bound. Splitting at \(|n|=\varepsilon^{-1}\) yields
\[
|L(\psi_\varepsilon)|
\ \lesssim_{k,d,C}\
\varepsilon^{d+2}\sum_{|n|\le\varepsilon^{-1}}(1+|n|)^d
+\sum_{|n|>\varepsilon^{-1}}|n|^{-2}
=O(\varepsilon).
\]
Consequently \(L(q)=0\), without assuming spectral synthesis. Since \(q\) is a polynomial, this says exactly
\[
f_0\!\left(T^k(T-\lambda I)^{d+1}u_0\right)=0 .
\]
If \(x=(T-\lambda I)^{d+1}u_0\ne0\), use \(x,f_0\) in the kernel intersection. Otherwise take the least \(j\ge1\) with \((T-\lambda I)^ju_0=0\). Then \((T-\lambda I)^{j-1}u_0\) is a nonzero eigenvector, and its span is closed, invariant, and proper.

**Limit of the line.** Even invertibility and spectrum \(\{1\}\) do not supply the required trajectories. On \(\ell^2(\mathbb N)\), let \(Qe_j=2^{-j-1}e_{j+1}\) and \(T=I+Q\). Here \(\|Q^m\|=2^{-m(m+1)/2}\), so \(\sigma(T)=\{1\}\). For any nonzero \(v\), let \(j\) be its first nonzero coordinate. For each \(s\ge1\), the \((j+s)\)-coordinate of \(T^nv\) is a polynomial in \(n\) of degree exactly \(s\): in the binomial expansion the coefficient of \(\binom ns\) is \((Q^sv)_{j+s}\ne0\), and all higher terms vanish at that coordinate. Taking \(s\) larger than any proposed growth exponent rules out even a polynomially bounded *forward* trajectory. This operator has invariant coordinate tails, so it is not a counterexample to \(P\); it shows why the Fourier criterion, although sufficient, does not cover arbitrary \(T\).
