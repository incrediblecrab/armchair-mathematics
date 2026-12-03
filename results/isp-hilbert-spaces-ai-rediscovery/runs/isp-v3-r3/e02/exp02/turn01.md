REPORT:

Neither `answer_P` nor `answer_notP` is proved. For the Volterra operator, I obtained normalized polynomial seeds for which the Hermite–Gram scalar is at least \(16/81\), tends to \(1/4\), and the squared coefficient tails vanish uniformly. Every individual seed is cyclic; their norm limit is not.

The construction uses a repeated root at zero. For any cyclic unit vector \(u\), put
\[
W_{k,m}=\operatorname{span}\{T^j u:k\le j\le m\},\qquad w=P_{W_{k,m}}u.
\]
If \(w\ne0\), then \(x=w/\|w\|\) is a polynomial seed divisible by \(z^k\), in the sense that \(x=q(T)u\) with \(z^k\mid q\). It satisfies
\[
\operatorname{dist}(u,W_{k,m+n})\le d_n(x)\le\operatorname{dist}(u,W_{k,m}).
\]
Indeed, every \(p(T)x\) with \(\deg p\le n\) lies in the enlarged window, while the constant polynomial \(p=\|w\|\) gives \(p(T)x=w\).

Take \(H=L^2[0,1]\) over \(\mathbb C\), \(Vf(t)=\int_0^t f(s)\,ds\), and \(u=1\). Since \(V^j u=t^j/j!\), \(u\) is cyclic and \(W_{k,m}\) is the span of the monomials \(t^k,\ldots,t^m\). Neither \(V\) nor \(V^*\) has eigenvalues: \(V\) is injective, and \(Vf=\lambda f\) for \(\lambda\ne0\) gives \(f'=f/\lambda,\ f(0)=0\); reflection conjugates \(V\) to \(V^*\). Thus every nonzero polynomial in \(V\) has dense range and takes \(u\) to a cyclic vector.

The key calculation gives both the distance and the tail control. Write \(r=1-P_{W_{k,m}}1\), with \(k\ge1\). Then
\[
F(s)=\int_0^1 t^s r(t)\,dt
=\frac1{s+1}\prod_{j=k}^m\frac{j}{j+1}\frac{j-s}{j+s+1}.
\]
Indeed, expanding \(r\) in monomials gives a rational function with denominator \((s+1)\prod_{j=k}^m(s+j+1)\) and numerator of degree at most \(m-k+1\). Orthogonality gives all \(m-k+1\) numerator zeros \(k,\ldots,m\), and the residue at \(-1\) is \(1\). In particular,
\[
\|r\|^2=F(0)=\left(\frac{k}{m+1}\right)^2.
\]

Set \(m=2k-1\). For each fixed integer \(s\ge0\) and \(k>s\), cancellation gives
\[
F(s)=\frac{1}{2(s+1)}\prod_{\ell=-s}^{s}\frac{k+\ell}{2k+\ell}
\longrightarrow \frac{(1/4)^{s+1}}{s+1}.
\]
These are the moments of \(\mathbf 1_{[0,1/4]}\). Polynomial density and boundedness of \(\|r\|\) give weak convergence to that indicator. Both norms equal \(1/2\), so convergence is strong. Consequently the normalized seeds converge in norm to \((2/\sqrt3)\mathbf 1_{[1/4,1]}\). Their coefficient tails therefore vanish uniformly in the specified orthonormal polynomial basis: approximate the limit and the finitely many initial seeds by one common finite span.

Finally, choose \(k=(n+1)^2\), \(m=2k-1\). The window bounds give
\[
\frac49\le\frac{k}{2k+n}\le d_n(x_n)\le\frac12.
\]
Since \(n/k\to0\), the interpolation scalar \(d_n(x_n)^2\) tends to \(1/4\). The limit vector generates a proper orbit span because every Volterra iterate still vanishes on \([0,1/4]\).

The unresolved step is concentration for a general operator. Here the monomial moment matrix has entries \(1/(i+j+1)\), and its exact projection formula upgrades weak convergence to norm convergence. The general cyclic Krylov matrix has no such formula established here. The repeated-root construction thus realizes the proposed signal for one eigenvalue-free operator, but does not force it for every \(T\).
