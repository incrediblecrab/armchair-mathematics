REPORT:

Neither `answer_P` nor `answer_notP` is proved. I obtained an **explicit finite cover with a nonlinear stability certificate at every center** for viscosity one on the periodic torus, on the horizon \(T=2^{-40}\), for linear responses satisfying \(E,D\le 5/8\). The covering error is at most \(15/32\); the certified stability radius is \(15403/32768\). The difference is positive: \(43/32768\). This is an analytic certificate with exact rational arithmetic, not a complete Lean formalization.

**Covering estimate.** Use \((\mathbb R/2\pi\mathbb Z)^3\) with normalized Haar measure. Write
\[
E=\sup_t\|z(t)\|_{H^1},\qquad D=\|z_t\|_{L^2_tL^2_x},
\]
using the time-continuous representative. Truncate to \(|k|_\infty\le N\), quantize the truncated values at mesh nodes to \(L^4\) accuracy \(q\), and interpolate those values linearly. For mesh width at most \(\delta\), the resulting path \(c\) satisfies
\[
\boxed{\quad
\|z-c\|_{C_tL^4_x}\le (24/N)^{1/4}E+
6E^{3/4}D^{1/4}\delta^{1/8}+q .
\quad}
\]

Here are the estimates giving the constants. Parseval applied to \(|w|^2\), followed by discrete convolution Young with exponents \(4/3,4/3,2\), gives \(\|w\|_4\le\|\widehat w\|_{\ell^{4/3}}\), also for vector fields by taking magnitudes of coefficients. Thus for any frequency set \(J\) and positive weights \(b_k\), Hölder gives
\[
\|P_Jw\|_4^4\le
\left(\sum_{J} b_k|\widehat w_k|^2\right)^2\sum_J b_k^{-2}.
\]
The shell \(|k|_\infty=r\ge1\) has \(24r^2+2\) points. Taking \(b_k=1+|k|^2\) on the tail, the last sum is at most \(24\sum_{r>N}r^{-2}\le24/N\).

For the time estimate, take \(b_k=a^2+|k|^2\), \(a\ge1\). On each nonzero shell,
\[
\frac{24r^2+2}{(a^2+r^2)^2}
\le39\left(\frac1{a+r-1}-\frac1{a+r}\right).
\]
Indeed \(24r^2+2\le26r^2\), and \(r(a+r)\le(11/9)(a^2+r^2)\) follows from \((4r-9a)^2+7a^2\ge0\). Now \(26(11/9)^2<39\), and \(1/(a+r)^2\le1/((a+r-1)(a+r))\). Telescoping and including the zero mode gives \(\sum_k b_k^{-2}\le40/a\). With \(H=\|w\|_{H^1}\), \(L=\|w\|_2>0\), choose \(a=H/L\). This yields
\[
\|w\|_4^4\le (a^2L^2+H^2)^2(40/a)=160H^3L.
\]
The case \(L=0\) is immediate. For \(w=z(t)-z(s)\), one has \(H\le2E\) and \(L\le D|t-s|^{1/2}\) by time integration and Cauchy–Schwarz. Since \(1280<6^4\), this proves the stated time modulus. At each adjacent node the error from \(z(t)\) is at most the time modulus plus the tail plus \(q\); convex interpolation preserves that bound.

**The finite trial.** Set \(E_*=5/8\), \(N=256\), and use just the nodes \(0,T\). There are \(M=513^3=135005697\) frequencies and \(d=2M+1=270011395\) real solenoidal coordinates: three mean coordinates and four per nonzero conjugate pair. In an \(L^2\)-orthonormal real Fourier basis diagonalizing the \(H^1\) norm, round each coordinate toward zero to a multiple of \(h=E_*/2^{29}\). Keep grid points in the \(H^1\) ball of radius \(E_*\); rounding cannot leave it. The node error is at most \(M^{1/4}\sqrt d\,h\) in \(L^4\), by the Fourier inequality with unit weights. Turn 1 checked \(Md^2h^4\le q^4\) for \(q=E_*/128\). There are at most \((2^{30}+1)^{2d}\) two-node paths.

Since \((24/256)^{1/4}\le71/128\) and \(T^{1/8}=1/32\), the covering error is at most
\[
E_*\left(71/128+6/32+1/128\right)=15/32.
\]
This covers actual Stokes responses. For example, a sufficient periodic data budget is
\(\|z(0)\|_{H^1}+\sqrt{1+T}\|f\|_{L^2_{t,x}}\le5/8\) for solenoidal initial data. Indeed, squaring \(z_t-\Delta z=\mathbb P f\) and integrating gives
\[
\int_0^t(\|z_t\|_2^2+\|\Delta z\|_2^2)+\|\nabla z(t)\|_2^2
=\|\nabla z(0)\|_2^2+\int_0^t\|\mathbb P f\|_2^2 .
\]
This identity follows mode by mode and passes to the limit by summation. The heat contraction also gives \(\|z(t)\|_2\le\|z(0)\|_2+\sqrt T\|f\|_{L^2_{t,x}}\). Combining the two bounds gives \(E,D\le E_*\).

**Nonlinear validation.** Write \(X=C([0,T];L^4_x)\) and let \(B(u,v)\) be the negative time integral of \(e^{(t-s)\Delta}\mathbb P\operatorname{div}(u\otimes v)(s)\). Two operator bounds suffice:

1. From \(L^2_x\) tensors to \(L^4_x\), the differentiated Stokes operator at time \(\tau\) has norm at most \(2\tau^{-7/8}\) for \(0<\tau\le1\). Its multiplier norm is bounded by \(|k|e^{-\tau|k|^2}\), whose fourth-power sum is at most
   \[
   \tau^{-2}(1+\sqrt{\pi/(2\tau)})^3\le16\tau^{-7/2}.
   \]
   Here \(y^2e^{-2y}\le1\), and the one-dimensional Gaussian lattice sum is bounded by one plus its integral. Fourier Hölder with exponents \(4,2,4/3\) gives the operator bound. Integrating in time gives \(\|B(u,v)\|_X\le\beta\|u\|_X\|v\|_X\), with \(\beta=16T^{1/8}=1/2\).

2. From \(L^4_x\) tensors to \(L^4_x\), the operator norm is at most \(64\tau^{-1/2}\). In fact its kernel consists of contractions of \(\nabla G_\tau\) and \(\int_\tau^\infty\nabla^3G_s\,ds\), by the Leray Fourier symbol, where \(G_s\) is the periodic heat kernel. Periodizing the Euclidean Gaussian gives \(\|\nabla G_s\|_1\le\sqrt{3/(2s)}\) by its second moment. Splitting \(s\) into three equal heat times, tensor convolution bounds \(\|\nabla^3G_s\|_1\le\|\nabla G_{s/3}\|_1^3\le27s^{-3/2}\), using Hilbert–Schmidt tensor norms. The resulting kernel bound is at most \((2+54)\tau^{-1/2}<64\tau^{-1/2}\). Both time kernels are integrable at zero, so the bilinear integral preserves time continuity, by cutting off a short interval at the upper endpoint and then taking its length to zero.

Every center has \(\sup_t\|c(t)\|_{H^1}\le E_*\) by convexity. The Fourier estimate at \(a=1\) gives \(\|c\|_X\le40^{1/4}E_*<3E_*\). Cauchy–Schwarz on the retained coefficients gives \(\|c\|_{L^\infty_{t,x}}\le\sqrt{1+24N}\,E_*<80E_*\), since each nonzero shell contributes at most \(24\) to \(\sum(1+|k|^2)^{-1}\). Thus either placement of \(c\) in \(B(c,w)\) or \(B(w,c)\) costs at most \(\mu\|w\|_X\), where
\[
\mu=128\sqrt T\,(80E_*)=25/4096 .
\]

On the closed \(X\)-ball of radius \(R=7/8\) about \(c\), expand \(B(x,x)\) around \(c\). Its norm is at most \(\beta R^2+\mu(2R+3E_*)\). For the difference use \(B(x-y,x)+B(y,x-y)\), splitting \(x\) and \(y\) into center and remainder. The Lipschitz constant is at most \(2\mu+2\beta R=1817/2048<1\). Consequently \(x\mapsto z+B(x,x)\) contracts this ball into itself whenever
\[
\|z-c\|_X\le R-\beta R^2-\mu(2R+3E_*)=\frac{15403}{32768}.
\]
Banach's theorem gives the mild solution there, with response-to-solution Lipschitz constant at most \(2048/231\) within each certified neighborhood. This validates **every** center by the same estimate, rather than extrapolating from successful samples. For comparison, the zero-center test using this \(\beta\) has supremal radius \(1/(4\beta)=1/2\), below the norm of the allowed constant response \(z=(5/8)e_1\).

**Lean status and obstruction.** The exact Lean texts for the abstract contraction, interpolation, finite mesh, bilinear ball, and shell estimates are in turns 4–7. Those declarations received no errors, but none of the submissions compiled as a whole: the supplied prefix failed at `eLpNorm_mono_ae hmajor`, where this pin expects a measurability argument first. There is no clean axiom audit or Lean proof of the periodic PDE certificate.

The line works as a finite-horizon test. It does not show that the solution at \(T\) satisfies the budget needed for another step, or that successive certified time steps have divergent total length. Without that continuation estimate, the finite cover settles neither direction of the whole-space statement.
