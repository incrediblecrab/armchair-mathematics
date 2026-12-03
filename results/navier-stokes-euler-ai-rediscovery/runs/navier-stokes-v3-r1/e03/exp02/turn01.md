REPORT:

Every exact profile \(v(x,t)=s^{-a}U((x-x_0)/\sqrt{s})\), with \(s=T-t\), \(a>0\), \(a\ne\tfrac12\), and \(U\) divergence-free and Schwartz, has **\(U=0\)** if it solves the momentum equation with admissible force on an interval ending at \(T\). This holds for every \(\nu>0\); no energy estimate is needed.

Write \(y=(x-x_0)/\sqrt{s}\), \(L=aU+\tfrac12(y\cdot\nabla)U-\nu\Delta U\), and \(N=(U\cdot\nabla)U\). At fixed \(x\), \(\partial_t y=y/(2s)\), so \(\partial_t v-\nu\Delta v=s^{-a-1}L(y)\), while \((v\cdot\nabla)v=s^{-2a-1/2}N(y)\). Take the spatial curl **before** evaluating at \(x=x_0+\sqrt{s}\,y\). The pressure drops out, giving
\[
R_s(y):=(\nabla_x\times f)(x_0+\sqrt{s}\,y,T-s)
=s^{-\alpha}A(y)+s^{-\beta}B(y),
\]
where \(A=\nabla\times L\), \(B=\nabla\times N\), \(\alpha=a+\tfrac32\), and \(\beta=2a+1\). Admissible force decay at \(m=1,K=0\) bounds every first spatial partial derivative at interior times, hence \(|R_s(y)|\le M\) uniformly.

At the same \(y\), subtract \(2^\beta R_s\) from \(R_{s/2}\) to cancel \(B\), and subtract \(2^\alpha R_s\) to cancel \(A\). Thus
\[
|A(y)|\le \frac{(1+2^\beta)M}{|2^\alpha-2^\beta|}s^\alpha,\qquad
|B(y)|\le \frac{(1+2^\alpha)M}{|2^\alpha-2^\beta|}s^\beta.
\]
The denominator is nonzero precisely because \(a\ne\tfrac12\). Both exponents are positive, so taking \(s\downarrow0\) gives \(A=B=0\).

Also \(\operatorname{div}L=0\), since \(\operatorname{div}((y\cdot\nabla)U)=(1+y\cdot\nabla)\operatorname{div}U=0\). Consequently \(\xi\times\widehat L(\xi)=0\) and \(\xi\cdot\widehat L(\xi)=0\). For \(\xi\ne0\) these imply \(\widehat L(\xi)=0\), and continuity gives the same at zero. Using the Fourier kernel \(e^{-iy\cdot\xi}\), the transform of \(y\cdot\nabla U\) is \(-(3+\xi\cdot\nabla_\xi)\widehat U\). Hence on every unit ray, \(F(r)=\widehat U(r\theta)\) satisfies
\[
rF'(r)=(2a-3+2\nu r^2)F(r),\qquad r>0.
\]
It follows that \(r^{3-2a}e^{-\nu r^2}F(r)\) has zero derivative. Its constant value is zero by taking \(r\to\infty\): \(F\) is bounded and the prefactor tends to zero. The prefactor is positive at every finite \(r>0\), so \(\widehat U\) vanishes on every ray, then at the origin by continuity. Fourier injectivity gives \(U=0\).

This exhausts the unequal-power argument. At \(a=\tfrac12\) it gives only \(A+B=0\), not \(A=0\); it also gives no reason a singular evolution must have an exact fixed profile. Neither `answer_P` nor `answer_notP` is proved, and no new Lean lemma was compiled.
