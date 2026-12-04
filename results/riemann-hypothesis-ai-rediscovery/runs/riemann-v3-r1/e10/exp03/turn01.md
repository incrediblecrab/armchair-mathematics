REPORT:

Neither `answer_P` nor `answer_notP` is proved. I obtained a paper certificate that \(\Re\zeta(\sigma\pm i\tau)>3/8\) for \(1/2\le \sigma\le1\), and a quantitative consequence for the proposed estimate: **an off-line zero would force large negative excursions of the masked sum on infinitely many dyadic intervals**. The missing step is an upper bound for those excursions. No new Lean compilation is claimed.

**Pairing, truncation, and Mellin transform.** Write \(w(t)=2-2\cos(\tau\log t)\), \(K(v)=1-e^{-v}\), and \(H(v)=e^{-v/4}-e^{-v}\). For \(x\ge0\) and integer \(N\ge1\), truncating \(U(x)\) after \(n=N\) has error at most
\[
4x\sum_{n>N}n^{-2}\le 4x/N,
\]
since \(0\le w\le4\) and \(0\le K(v)\le v\). In particular the sum converges absolutely. Now \(w(2m)=w(m)\), \(\mu(2m)=-\mu(m)\) for odd \(m\), and \(\mu(n)=0\) for \(4\mid n\). Pairing \(m\) and \(2m\) therefore gives exactly
\[
U(x)=\sum_{m\ {\rm odd}}\mu(m)w(m)H(x/m^2).
\]

For \(1/2<\Re z<1\), the transform is
\[
F(z):=\int_0^\infty U(x)x^{-1-z}\,dx
=\frac{\Gamma(1-z)}{z}
\bigl[2D(2z)-D(2z+i\tau)-D(2z-i\tau)\bigr].
\]
Indeed, integration by parts gives \(\int_0^\infty K(v)v^{-1-z}dv=\Gamma(1-z)/z\): the boundary term vanishes at zero because \(\Re z<1\), and at infinity because \(\Re z>0\). Substituting \(x=n^2v\) gives the factor \(n^{-2z}\). For \(u=\Re z\), the sum of absolute integrals is at most \(4\Gamma(1-u)\sum_n n^{-2u}/u<\infty\). Expanding \(w(n)=2-n^{i\tau}-n^{-i\tau}\) and using the absolutely convergent Möbius series for \(D=1/\zeta\) proves the identity.

**Independent zero-free certificate.** Let \(s=\sigma\pm i\tau\), \(1/2\le\sigma\le1\). Strict midpoint and trapezoid bounds for \(\int_1^2dt/t\) give \(2/3<\log2<3/4\); hence \(8<\tau<10\). Euler–Maclaurin at \(4\) gives
\[
\zeta(s)=\sum_{n=1}^3 n^{-s}+\frac{4^{1-s}}{s-1}
+\frac{4^{-s}}2+\frac{s\,4^{-s-1}}{12}+R(s),\qquad
|R(s)|\le \frac{|s(s+1)|\,4^{-\sigma-1}}{12(\sigma+1)}
<\frac{104}{144}.
\]
The bound follows from the integral remainder with periodic \(B_2\), using \(\sup_{[0,1]}|B_2|=1/6\); that integral converges for \(\Re s>-1\), so the formula continues from \(\Re s>1\).

Both \(2^{-s}\) and \(4^{-s}\) are positive real numbers. Thus the first sum has real part at least \(1+2^{-\sigma}-3^{-\sigma}\ge1\). The pole term has real part at least \(-1/64\), since \(4^{1-\sigma}(1-\sigma)\le1\) and \(\tau^2>64\). The next two real parts are at least \(1/8\) and \(0\), respectively. Consequently
\[
\Re\zeta(s)>1-\frac1{64}+\frac18-\frac{104}{144}
=\frac{223}{576}>\frac38.
\]

**What an off-line zero would force.** Suppose \(\rho\) is a zero with \(1/2<\Re\rho<1\), and put \(\beta=\Re\rho/2\). The meromorphic right side defining \(F\) must have a pole at some \(z_0=(\rho+ik\tau)/2\). Otherwise the principal parts \(p_k\) of \(D(s+ik\tau)\) at \(s=\rho\) satisfy \(2p_k=p_{k-1}+p_{k+1}\) for every \(k\), since the gamma prefactor is finite and nonzero there. Then \(p_k\) is affine in \(k\). The recurrent sampling nonzeros from the research log give two distinct indices with \(p_k=0\), contradicting \(p_0\ne0\).

If this pole has order \(d\), then, writing \(U_-=\max(-U,0)\), I obtain
\[
\limsup_{j\to\infty}
\frac{\displaystyle\int_{2^j}^{2^{j+1}}U_-(x)\,dx}
     {2^{j(1+\beta)}(1+j)^{d-1}}>0.
\]
Here is the argument. If the limsup were zero, the tail transform \(B(z)=\int_1^\infty U_-(x)x^{-1-z}dx\) would converge absolutely for \(\Re z>\beta\), with \(B(\beta+u)=o(u^{-d})\) as \(u\downarrow0\). Indeed, bound each dyadic weight by its left-endpoint value and use \(\sum_{j\ge0}(1+j)^{d-1}2^{-ju}=O(u^{-d})\), splitting off a finite prefix to obtain little‑\(o\).

Let \(C(z)=\int_0^1 U(x)x^{-1-z}dx\), holomorphic for \(\Re z<1\) since \(U(x)=O(x)\). The tail transform of \(U_+=\max(U,0)\) initially equals \(F-C+B\). This expression is analytic at every real point in \((\beta,1)\): the shifted reciprocals are regular by the certificate above or the Euler product, and the unshifted reciprocal is regular by the alternating eta series on \((0,1)\), the removable reciprocal zero at \(1\), and the Euler product above \(1\).

Positivity now forces the \(U_+\) integral to converge for every real \(\sigma>\beta\). Otherwise its abscissa \(b>\beta\) would be a regular point of its continuation. Taylor-expand at \(b+\delta\) and evaluate at \(b-\delta\), taking \(\delta>0\) small enough to stay inside the analytic disk. The Taylor terms are integrals with nonnegative factors \((2\delta\log x)^n/n!\); monotone convergence sums them to the defining integral at \(b-\delta\), contradicting the abscissa.

Thus the integral for \(F\) converges absolutely on \(\beta<\Re z<1\). For small \(u>0\), taking absolute values there gives
\[
|F(z_0+u)|\le O(1)+F(\beta+u)+2B(\beta+u)=o(u^{-d}).
\]
The \(O(1)\) covers the integral on \((0,1)\), and \(F\) is regular at the real point \(\beta\) by the same zero-free certificate. This contradicts the order-\(d\) pole and proves the limsup claim. In particular, the proposed signed upper bound would exclude \(\rho\) by taking \(0<\varepsilon<\beta-1/4\).

**Why the estimate remains open.** Even *after odd-index pairing*, taking negative parts term by term costs \(\gg X^{3/2}\) along \(X=4^j\). To see this, put \(Y=2^j\) and take squarefree \(m\equiv1\bmod6\) in \(I=[3Y/2,5Y/3]\). There are \(\gg Y\) such \(m\): from \(|I|/6+O(1)\) candidates, sieving \(p^2\mid m\) removes at most \((|I|/6)\sum_{n\ge5}n^{-2}+O(\sqrt Y)\), and the sum is at most \(1/4\). Each pair \(m,3m\) has opposite Möbius signs, and no index repeats. Their rescaled locations lie in \([3/2,5/3]\) and \([9/2,5]\), both bounded away from powers of two, so their masks are uniformly bounded below. For \(X\le x\le2X\), both kernel arguments lie in \([1/25,8/9]\), where \(H\) has a positive minimum. Each pair therefore supplies a termwise negative part of at least a fixed positive constant. Integrating gives the claimed cost.

This rules out a termwise majorant of the required size, not the signed estimate itself. I did not establish cancellation after summation strong enough to prove that estimate, or find a zero that refutes it.
