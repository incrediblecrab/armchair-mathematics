REPORT:

For the cyclic contraction \(Tf(t)=tf(t)\) on \(L^2([0,1],dt)\), with \(e=1\), I obtained an **exact schedule criterion**. If \(C_J\) is the coherent-chain optimum at depth \(J\), then
\[
\inf_J C_J>0
\quad\Longleftrightarrow\quad
b:=\inf_{j\ge1}\frac{m_j-1}{2^j}>0.
\]
Thus \(m_j=2^j+1\) works, but even a subsequence on which \(m_j/2^j\to0\) destroys the gap. This operator and its adjoint have no eigenvalues, since every level set of \(t\) has measure zero. Its Krylov space \(E_m\) consists of the polynomials of degree at most \(m-1\), and \(e\) is cyclic by polynomial density. This is a mathematical partial result, not a Lean proof of either answer.

**Necessity.** For every nonzero polynomial \(q\) of degree \(d\) and every even \(k\),
\[
d_k(q)^2\le \frac{\pi d}{k+1}.
\]
To see this, put \(N=k/2\) and lift \(t\) to the unit circle by \(t=(2+z+z^{-1})/4\), using normalized Haar measure. Write \(L_N=\operatorname{span}\{z^s:|s|\le N\}\). Multiplication by \(q(t)\) is injective, so \(qL_N\) has codimension \(2d\) in \(L_{N+d}\). The squared distances of the orthonormal basis monomials of \(L_{N+d}\) to \(qL_N\) sum to \(2d\), the rank of the complementary projection. Hence some \(z^s\), \(|s|\le N\), has squared distance at most \(2d/(2N+1)\).

Multiply its best approximation by \(z^{-s}\), then average under \(z\mapsto z^{-1}\). The error in approximating \(1\) does not increase. Since \(q(t)\) is reflection invariant, the resulting approximant is \(q(t)\) times a symmetric Laurent polynomial of bandwidth at most \(2N\), hence \(q(t)p(t)\) with \(\deg p\le k\). The pushforward circle measure is \(d\nu=dt/(\pi\sqrt{t(1-t)})\), so \(dt\le(\pi/2)d\nu\). This proves the bound. In particular,
\[
C_J\le\min_{j\le J}\frac{\pi(m_j-1)}{2^j+1},
\]
even without imposing coherence.

**Sufficiency.** Suppose \(b>0\). Set \(n_j=m_j-1\) and choose \(a=\min\{1/8,(b/45)^2\}\). The construction needs polynomials that both change slowly in norm and have a zero at \(0\) of order proportional to their degree. Use the Bernstein polynomials \(Q_n=B_nf\) of the function
\[
f(t)=
\begin{cases}
0&t\le a,\\
(t-a)^2/(2a)&a<t<2a,\\
t-3a/2&t\ge2a .
\end{cases}
\]
In the Bernstein sum, the coefficient \(f(i/n)\) vanishes for \(i\le an\). Consequently \(t^{\lfloor an\rfloor+1}\) divides \(Q_n\), while \(Q_n(1)=f(1)>0\).

The coherence estimate is \(\|Q_n-f\|_2\le 5\sqrt a/n\). Indeed, write \(Q_n(t)=\mathbb E f(S)\) for \(nS\sim\mathrm{Binomial}(n,t)\). Since \(f'\) is \(1/a\)-Lipschitz and \(\mathbb ES=t\), the pointwise error for \(t\le4a\) is at most \(\operatorname{Var}(S)/(2a)\le2/n\). For \(t\ge4a\), subtract the affine function \(t-3a/2\), which Bernstein approximation reproduces exactly. Its difference from \(f\) is supported on \([0,2a]\) and bounded by \(3a/2\). Chebyshev's inequality gives \(\Pr(S\le2a)\le4/(nt)\), so the error there is at most \(6a/(nt)\). Integrating the two squared bounds gives at most \(16a/n^2+9a/n^2\).

Now \(\|f\|_2\ge 1/\sqrt3-3a/2>1/3\), by comparison with \(t\). Normalizing \(Q_n\) therefore gives a vector within \(30\sqrt a/n\) of \(f/\|f\|_2\). Taking \(x_j=Q_{n_j}/\|Q_{n_j}\|_2\) yields
\[
\|x_{j+1}-x_j\|_2
\le30\sqrt a(1/n_j+1/n_{j+1})
\le 2^{-j}.
\]

It remains to check the gap at the *growing* degree, not just for each fixed polynomial. In \(L^2(dt)\),
\[
\operatorname{dist}\bigl(1,\operatorname{span}\{t^r,\ldots,t^D\}\bigr)
=\frac r{D+1}\qquad(1\le r\le D).
\]
Indeed, the squared distance is the Gram determinant ratio for adjoining \(t^0\). The Gram entries are \(1/(u+v+1)\), so the Cauchy determinant formula gives the ratio \(\prod_{i=r}^D(i/(i+1))^2\). With \(k=2^j\), every \(p x_j\) for \(\deg p\le k\) belongs to this span with \(r=\lfloor an_j\rfloor+1\) and \(D=n_j+k\). Thus
\[
d_{2^j}(x_j)\ge\frac{\lfloor an_j\rfloor+1}{n_j+2^j+1}
\ge \frac{ab}{b+2}=:g>0.
\]
The same chain works at every depth. For \(m_j=2^j+1\) this gives \(C_J\ge 6075^{-2}\) for all \(J\). In particular the actual relative losses \(\eta_J=1-C_{J+1}/C_J\) are summable: \(\sum_{J=1}^N\eta_J\le\log(C_1/C_{N+1})\le-2\log g\).

**Remaining obstruction.** The high-order zero gives an extension certificate here because the Lebesgue moment matrix gives a lower bound uniform in the stage degree. I did not establish a corresponding estimate for a general operator’s Krylov Gram matrices. The schedule criterion therefore rules out a class of schedules even in this model, but settles neither `answer_P` nor `answer_notP`.
