I have no Lean proof of `answer_P` or `answer_notP`. The statement is the classical complex Hilbert-space invariant subspace problem, for which I know of no accepted resolution. **The factorial-block operator in the second attack can, however, be ruled out as a counterexample.** Here is an analytic argument, followed by exact tests for the other two attacks.

**Factorial blocks: a noncyclic restart-supported vector.** Map the candidate space into the Hardy space \(H^2(\mathbb D)\) by
\[
Je_n=\beta_n z^n,\qquad \beta_n=\frac1{n!a_n}.
\]
For \(n=N_j+k\), \(\beta_n=\binom nk^{-1}\le1\), so \(J\) is bounded; crucially, \(\beta_{N_j}=1\). The feedback row gives the exact intertwining
\[
JT=VJ,\qquad (Vf)(z)=\int_1^z f(w)\,dw.
\]
Indeed, both sides on \(e_n\) equal \(\beta_n(z^{n+1}-1)/(n+1)\). The primitive based at \(1\) is bounded on \(H^2\): the primitive based at \(0\) is bounded, and its value at \(1\) is a bounded functional by \(\sum_{n\ge0}(n+1)^{-2}<\infty\).

The triangular restart indices allow a heat-kernel construction. Choose a nonzero smooth even \(2\pi\)-periodic function \(g\) vanishing near \(0\) and satisfying \(g(t+\pi)=-g(t)\). For example, take an even bump supported near \(\pm\pi/3\) and subtract its translate by \(\pi\). Set
\[
x_{N_j}=2\widehat g(2j+1),\qquad x_n=0\ \text{off the restarts},\qquad f=Jx.
\]
Then \(x\ne0\): only odd Fourier modes occur, and evenness pairs the positive and negative modes. Its coefficients are rapidly decreasing. Since \(8N_j=(2j+1)^2-1\), one has the **exact** identity
\[
f(e^{-s})=e^{s/8}\big(e^{(s/8)\Delta}g\big)(0),\qquad s>0.
\]
The periodized Gaussian heat kernel and the positive distance from \(0\) to \(\operatorname{supp}g\) give \(f(e^{-s})=O(e^{-c/s})\) for some \(c>0\) as \(s\downarrow0\). Thus \(|f(r)|=O(e^{-b/(1-r)})\) for some \(b>0\). Integration from \(1\) preserves this last bound with the **same** \(b\), so it holds for every \(V^k f\).

To see why this obstructs cyclicity in norm, fix \(0<d<b/2\) and let \(S_d(z)=\exp[-d(1+z)/(1-z)]\), a singular inner function. Each \(h=V^k f\) belongs to \(S_dH^2\). Indeed, \(h\) is bounded and continuous on the closed disk. In the coordinate \(w=(1+z)/(1-z)\), the function
\[
e^{dw}h\big((w-1)/(w+1)\big)
\]
is bounded on the imaginary axis by boundedness of \(h\), and on the positive real axis by its radial decay. It has at most exponential growth. The Phragmén–Lindelöf theorem in each right quadrant therefore makes it bounded throughout the right half-plane. This proves \(h/S_d\in H^\infty\).

Consequently \(J\) sends the entire closed cyclic subspace of \(x\) into the closed subspace \(S_dH^2\). But \(Je_0=1\notin S_dH^2\): \(1/S_d\) grows exponentially on the radius, faster than the \(H^2\) point-evaluation bound \((1-r^2)^{-1/2}\). The cyclic subspace of \(x\) is thus nonzero, closed, invariant, and misses \(e_0\). This does not decide cyclicity of the specific vector with coefficients \(1/(j+1)\); a different restart vector suffices to disqualify \(T\).

**Characteristic functions.** The relevant established result is the Sz.-Nagy–Foiaș correspondence between invariant subspaces and regular factorizations of the characteristic function. For a strict contraction the boundary values here are unitary. In the semicircle example, \(\Theta(z)(\zeta)=(z-r\zeta)/(1-zr\bar\zeta)\). Taking \(\Psi=\Theta\) on one semicircle and \(I\) on the other, and reversing the choices for \(\Phi\), gives the exact analytic product; both factors are nonconstant.

There is also a Fourier certificate for a **nonreducing** triangular test. Let \(J_0:M\hookrightarrow H\) include a known nonzero proper closed invariant subspace, \(A=C|_M\), and \(E=D_CJ_0D_A^{-1}\). Then \(E\) is an isometry since \(J_0^*D_C^2J_0=D_A^2\). Put \(\Psi=I-EE^*+E\Theta_AE^*\). Writing \(\Theta_j\) for the coefficients of \(\Theta_C\), for every \(k\ge1\) one gets
\[
\sum_{j\ge0}\Theta_j\Psi_{j+k}^*
=\left(\sum_{j\ge0}\Theta_jD_CC^j\right)J_0A^{k-1}D_{A^*}E^*=0.
\]
The parenthesized sum through \(j=m\) telescopes to \(-D_{C^*}(C^*)^m C^{m+1}\), which tends to zero in norm. Hence \(\Phi=\Theta_C\Psi^*\) on the circle extends analytically and \(\Theta_C=\Phi\Psi\). Both factors are nonconstant: \(\Theta_A'(0)=D_{A^*}D_A\) is invertible, and on the nonzero space \(E(M)^\perp\), \(\Phi\) agrees with \(\Theta_C\), whose derivative at zero is likewise invertible. This applies, for example, to diagonal blocks \(rM_\zeta\) coupled by an upper-right block \(\epsilon U\), where \(Uf(\zeta)=f(-\zeta)\) and \(0<\epsilon<1-r\). The coupling exchanges the semicircles; the first summand is invariant but not reducing. The missing general step is finding the divisor **without already having \(M\)**.

**Ternary root test.** For \(a_0\ne0\), the displayed intertwiner \(L\) does give a closed proper invariant range if the bounded root exists: its last coordinate bounds \(L\) below, and its range contains no nonzero vector with last coordinate zero. The measurable-symbol obstruction is valid for nonsingular weighted-composition roots with nonvanishing weights. A symbol whose cube is the odometer commutes with the odometer, so \(\sigma(t)-t\) is invariant and hence almost everywhere constant by ergodicity. Its value would solve \(3b=\pm1\) in \(\mathbb Z_3\). This excludes only composition roots: even the unweighted odometer unitary has a bounded cube root by Borel functional calculus.

For a cyclic weighted matrix \(V_h\) of size \(n=3^h\) with nonzero weight product \(\gamma\), the finite enumeration is exact. Its eigenvalues are the distinct \(\mu^n=\gamma\), with projections \(P_\mu=n^{-1}\sum_{l=0}^{n-1}\mu^{-l}V_h^l\). Every root is \(\sum_\mu b_\mu P_\mu\) with \(b_\mu^3=-a_0^2\mu\), since a root commutes with \(V_h\). The projections need not be orthogonal: the scalar branch magnitudes alone give no uniform operator bound. I have no compatible bounded strong limit for the logged \(W\).

**Known landmarks.** Beyond normal operators and operators with disconnected spectrum, useful positive results include Lomonosov’s theorem for nonscalar operators commuting with a nonzero compact operator, Scott Brown’s theorem for subnormal operators, and the Brown–Chevreau–Pearcy theorem for contractions whose spectrum contains the unit circle. The last hypothesis is lost upon scaling to a strict contraction. Enflo’s and Read’s Banach-space counterexamples, including Read’s on \(\ell^1\), do not give Hilbert-space counterexamples.
