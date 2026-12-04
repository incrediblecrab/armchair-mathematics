I know no accepted resolution of the complex Hilbert-space invariant subspace problem, and I have no Lean proof of `answer_P` or `answer_notP`. The factorization and moment tests can be calibrated exactly. For the Read construction, there is a precise obstruction to check, but I do not know its value for the James-space example.

**1. Characteristic functions.** The relevant results are the Sz.-Nagy–Foiaș model and its **regular factorization theorem**. Multiplying \(T\) by a nonzero scalar preserves its invariant subspaces, so one may arrange \(\|T\|<1\). Then \(T^n,T^{*n}\to0\) in norm, and its characteristic function is two-sided inner. For an inner factorization \(\Theta=FG\),
\[
K_\Theta=K_F\oplus F K_G,
\]
and \(F K_G\) is invariant for the compressed shift. The converse follows by lifting an invariant subspace to a shift-invariant subspace of the Hardy space and applying Beurling–Lax–Halmos. Thus the model identifies the desired factorization; it does not supply a nontrivial one.

The finite-matrix precedent is **Blaschke–Potapov factorization**. There is a specific obstacle to extending its zero-removal algorithm: for a strict contraction,
\[
D_{T^*}\Theta_T(z)=(zI-T)(I-zT^*)^{-1}D_T.
\]
The two defect operators are invertible. Hence \(\ker\Theta_T(\alpha)\ne0\) exactly when \(\alpha\) is an eigenvalue of \(T\). Peeling off a right elementary Blaschke–Potapov factor at \(\alpha\) requires just such a kernel. Even multiplication by \(t/2\) on \(L^2[0,1]\) has invariant subspaces but no eigenvalues to start this algorithm.

For the proposed matrix, put \(a=3/5,\ b=4/5,\ D(z)=\operatorname{diag}(z,1)\), and \(P_1=\operatorname{diag}(1,0)\). Direct multiplication gives
\[
\Theta(z)=
\begin{pmatrix}bz&-a\\az^2&bz\end{pmatrix}
=\operatorname{diag}(1,z)
\begin{pmatrix}b&-a\\a&b\end{pmatrix}D(z).
\]
Thus \(L=P_1\) passes both the periodicity and analyticity tests. For the half split, writing \(z=e^{it}\) gives \(K(t)=D(z)^*K(0)D(z)\). Consequently \(GD^*\) has constant right generator \(i(K(0)/2-P_1)\), where
\[
K(0)/2-P_1=\tfrac12\begin{pmatrix}-b^2&ab\\ab&b^2\end{pmatrix}.
\]
Its eigenvalues are \(\pm b/2\), so the monodromy eigenvalues are \(e^{\pm4\pi i/5}\). The determinant returns to one; the matrix does not.

**2. Transfer from Read’s operator.** The bidual test is **Gantmacher’s weak compactness theorem**: \(S\) is weakly compact exactly when \(S^{**}X^{**}\subseteq X\), identifying \(X\) with its canonical image. Thus \(R-\lambda I\) passes this test exactly when the induced operator on \(X^{**}/X\) equals \(\lambda I\). Passing is not enough: the Davis–Figiel–Johnson–Pełczyński theorem gives factorization through a *reflexive* space, not necessarily a Hilbert space. For Read’s \(\ell^1\) example the test already rules out every translate: by the Schur property weakly compact operators into \(\ell^1\) are compact, and a compact translate has invariant subspaces.

For an \(\ell_r\)-sum, \(1<r<\infty\), of order-one quasi-reflexive James spaces, the bidual quotient is the \(\ell_r\)-sum of their one-dimensional quotients. Thus **one nonzero off-diagonal quotient coefficient** suffices to rule out every translate; two unequal diagonal coefficients also suffice. I do not know those coefficients for Read’s James-space operator from memory. If the test passes, the proposed uniform prefix-form bound really is sufficient: a diagonal subsequence gives a limiting positive form on the basis span, the upper bound extends it continuously to \(X\), and the lower bound makes \(x\mapsto (R-\lambda I)x\) bounded in its Hilbert seminorm. The transfer then works for the reason stated: \(\overline{\bar B M}=X\) implies \(M\supseteq\bar A\bar B M\) is dense. No uniform prefix bound is established here.

**3. Polynomial-core false positive.** The spectral theorem gives the exact distinction: a vector \(p\) for multiplication by \(t\) is cyclic iff it is nonzero almost everywhere. Indeed, polynomials are dense in \(L^2(|p|^2\,dt)\), and multiplication by \(p\) maps that space isometrically onto the functions supported where \(p\ne0\). Hence every nonzero polynomial is cyclic, even though \(L^2[0,1/2]\), extended by zero, is invariant.

Put \(n=d-1\). If the moments of \(p\bar q\) vanish through degree \(2n\), testing against \(\bar p q\) gives \(\int_0^1|pq|^2=0\), impossible for nonzero polynomials. The cutoff is sharp for \(n\ge1\): split the \(2n\) real roots of the shifted Legendre polynomial into two groups of \(n\); the resulting factors have vanishing pair moments through degree \(2n-1\) by orthogonality. For the normalized endpoint powers, the integrand is nonnegative and decreases with \(k\), so the largest moment is exactly
\[
(2n+1)\int_0^1t^n(1-t)^n\,dt=\binom{2n}{n}^{-1}.
\]
This is a benchmark for that pair, not a lower bound for all pairs.

Known affirmative Hilbert-space cases include normal operators (spectral theorem), subnormal operators (Scott Brown), nonscalar operators commuting with a nonzero compact operator (Lomonosov), and contractions whose spectrum contains the unit circle (Brown–Chevreau–Pearcy). None covers an arbitrary strict contraction: scaling preserves invariant subspaces but does **not** preserve the unit-circle spectrum hypothesis.
