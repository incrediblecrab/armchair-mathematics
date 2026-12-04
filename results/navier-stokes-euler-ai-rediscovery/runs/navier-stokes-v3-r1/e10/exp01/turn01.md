REPORT:

**Finite-time breakdown of the maximal strong solution requires**
\[
\int_0^T\|b(\cdot,t)\omega(\cdot,t)\|_2^2\,dt=\infty
\]
**for the adaptive radius and threshold in the question.** This is an analytic continuation criterion, not a Lean proof of `answer_P` or `answer_notP`.

Write \(Z=\|\omega\|_2^2\), \(G=\|\nabla\omega\|_2\), \(B=\|b\omega\|_2\), and \(F=\|\operatorname{curl}f\|_2\). On every finite time interval, \(\|f\|_2\) and \(F\) are bounded: take \(K=3\) and \(m=0,1\) in force admissibility and use \((1+|x|)^{-3}\in L^2(\mathbb R^3)\). Likewise the initial velocity lies in every \(H^m\). On the strong branch the kinetic energy identity gives
\[
\|u(t)\|_2\le \|u_0\|_2+\int_0^t\|f(s)\|_2\,ds.
\]
Substituting this bound back into the identity and using \(\|\nabla u\|_2^2=Z\) by incompressibility gives \(\int_0^T Z\,dt<\infty\), even if \(T<\infty\) is the maximal time.

At a regular time, put \(H=\{|\omega|>1\}\), \(L=H^c\). Write the strain as \(S=\mathcal T\omega\), where \(\mathcal T\) is the order-zero Calderón–Zygmund operator obtained by differentiating Biot–Savart and symmetrizing. The enstrophy identity is
\[
\tfrac12 Z'+\nu G^2
=\int \omega\cdot S\omega+\langle\omega,\operatorname{curl}f\rangle .
\]
Split stretching by target first, then by source.

- **Low target, arbitrary source.** The absolute contribution is at most \(\|S\|_2(\int_L|\omega|^4)^{1/2}\le CZ\), since \(|\omega|^4\le|\omega|^2\) on \(L\).
- **High target, low source.** Apply the \(L^3\) singular-integral bound *before* taking absolute values in the kernel. Since \(\|\mathbf1_L\omega\|_3^3\le Z\), the absolute contribution is at most
  \[
  \|\omega\|_3^2\|\mathcal T(\mathbf1_L\omega)\|_3
  \le C\|\omega\|_2\|\omega\|_6 Z^{1/3}
  \le C Z^{5/6}G.
  \]
  No derivative of the threshold cutoff is needed.

For the remaining high–high interaction, let \(a=\omega(x)\) and \(e=(x-y)/|x-y|\). In the Biot–Savart strain kernel contracted against \(a\) twice, the numerator is a constant times \((a\cdot e)\,a\cdot(e\times\omega(y))\). Indeed, the identity-matrix terms of the distributional Hessian of the Newton potential vanish under this contraction by antisymmetry. The absolute kernel is therefore bounded by
\[
C|a|^2|\omega(y)|\,|\sin\angle(a,\omega(y))|\,|x-y|^{-3}.
\]

- **Far high–high.** Drop the sine. Since \(\int_{|z|\ge r}|z|^{-6}dz=4\pi/(3r^3)\), Cauchy–Schwarz in the source variable bounds the contribution by \(CZr^{-3/2}\sqrt Z\). For \(r=(1+Z)^{-1/3}\), the coefficient \(r^{-3/2}\sqrt Z=\sqrt{Z(1+Z)}\) is at most \(1+Z\).
- **Near high–high.** Use the supremum at the **source** \(y\): the sine is at most \(b(y)\sqrt{|x-y|}\). The contribution is thus bounded by
  \[
  C\int |\omega(x)|^2 I_{1/2}(b|\omega|)(x)\,dx
  \le C\|\omega\|_3^2 B
  \le C\sqrt Z\,G B.
  \]
  Here \(I_{1/2}\) has kernel \(|z|^{-5/2}\), and Hardy–Littlewood–Sobolev gives \(L^2\to L^3\). This also gives absolute integrability for passing from truncated kernels to the near-term limit. The supremum defining \(b\) is measurable: one can restrict the test points \(x\) to a countable dense set because the test conditions are open and the quotient is continuous there. On compact regular time intervals \(b\le\sqrt r\,\|\nabla\omega\|_\infty\), since the tested vectors have magnitude greater than one.

Absorb \(CZ^{5/6}G\) and \(C\sqrt Z\,GB\) using \(\nu G^2/4\) each. Their remainders are \(C_\nu Z^{5/3}\) and \(C_\nu ZB^2\), respectively. The force costs at most \((F^2+Z)/2\). Dividing by \(1+Z\) and using \(Z^{5/3}\le(1+Z)^2\) now gives
\[
\frac{d}{dt}\log(1+Z)\le C_\nu(1+Z+B^2+F^2).
\]
If \(\int_0^T B^2<\infty\), every term on the right is integrable, so \(\sup_{t<T}Z(t)<\infty\). Together with the kinetic energy bound this gives a uniform \(H^1\) bound. Local strong \(H^1\) well-posedness then gives a common positive restart lifespan from times approaching \(T\): the viscosity is fixed, the data norms are uniformly bounded, and the force is bounded in \(L^\infty_tL^2_x\) through \(T+1\). Uniqueness patches that restart to the branch beyond \(T\), proving the criterion.

**What remains uncontrolled is the time integral of \(B^2\).** Even a pointwise bound in terms of enstrophy alone is impossible for admissible initial data. For example, take \(u=\operatorname{curl}(\chi x_1^2x_3 e_3)\) with \(\chi\) smooth, compactly supported, and equal to one on \(B(0,2)\). There \(\omega=(2x_1,0,-2x_3)\), so two small balls around \(e_1,e_3\) have vorticity of magnitude greater than one with cross-ball angle sine bounded below. Set \(u_\lambda(x)=\lambda^{1/2}u(\lambda x)\). Its enstrophy, hence its adaptive radius, is unchanged. For large \(\lambda\), the rescaled balls are within that radius and their separation is of order \(\lambda^{-1}\). Thus \(b_\lambda\ge c\sqrt\lambda\) on the first ball, which retains a fixed positive enstrophy mass, giving \(B_\lambda^2\ge c'\lambda\). This is not a blowup example: it rules out a static closure of the estimate, not a dynamical one. Neither direction of \(P\) is settled.
