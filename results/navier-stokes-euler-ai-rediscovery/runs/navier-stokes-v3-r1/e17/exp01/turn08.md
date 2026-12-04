REPORT:

Neither `answer_P` nor `answer_notP` is proved. **One admissible datum passes the full Fourier-cutoff test:** at \(\nu=1\), the sharp radius \(N=7\) gives exactly \(m=2\) slabs on \([0,2H]\) for every \(H\ge1\), with
\[
8K\,2^m\delta_7=32K\delta_7\le \frac{2601}{128000}<\frac1{48}.
\]
The discarded convection is nonzero: at least \(16/17\) of its squared \(L^2\) norm survives the Leray projection. This is an analytic certificate, not a Lean proof of `NSGlobalSol`.

**Full defect estimate.** Use angular frequencies, so the heat multiplier is \(e^{-\nu t|\xi|^2}\). For input supported in \(|\xi|>N\), split the heat evolution into two half-steps. The first has \(L^2\to L^2\) norm at most \(e^{-\nu N^2t/2}\); the second maps \(L^2\to L^5\) with norm at most \((\nu t)^{-9/20}\), by spatial Young’s inequality and the Gaussian \(L^{10/7}\) norm. The resulting time kernel \(k(t)=(\nu t)^{-9/20}e^{-\nu N^2t/2}\) satisfies
\[
\|k\|_{10/7}
=\big[(5/7)^{-5/14}\Gamma(5/14)\big]^{7/10}\nu^{-7/10}N^{-1/2}
<3\nu^{-7/10}N^{-1/2}.
\]
Indeed, \(k^{10/7}=(\nu t)^{-9/14}e^{-5\nu N^2t/7}\), giving the equality by Gamma integration. At \(\nu=N=1\), splitting at \(t=1\) bounds the integral by \(14/5+7/5\), whose \(7/10\) power is less than \(3\). Time Young’s inequality, extending the residual by zero outside the interval, thus charges **all** of \(R_N\) by \(3\nu^{-7/10}N^{-1/2}\|R_N\|_2\). The initial heat tail must be added unless it vanishes.

**Datum and discarded modes.** Let \(q(r)\) be the Fourier transform of a smooth radial probability density supported in the radius-\(1/6\) ball in \(\mathbb R^3\), and set
\[
F(r)=\big[\operatorname{sinc}(r/3)q(r)\big]^2,\qquad \operatorname{sinc}(s)=\sin(s)/s.
\]
The sinc factor is the transform of uniform probability on the radius-\(1/3\) sphere. Convolution of the frequency supports shows that \(F\) is nonnegative Schwartz with spectral radius at most \(2(1/3+1/6)=1\). Also
\[
F(r)\le\min(1,9/r^2),\qquad F(r)\ge[(7/9)(17/18)]^2>1/2\quad(0\le r\le2),
\]
the lower bound following from \(\cos u\ge1-u^2/2\) in each probability average.

In coordinates \((x,y,z)\), write \(r=\sqrt{y^2+z^2}\), \(a=F(|x|)\), \(h=F(r)\), \(b=(0,-zh,yh)\), and \(d=(0,-yh^2,-zh^2)\). Define
\[
w=Ae^{-t}a\cos(5x)b,\qquad L=\tfrac12 A^2e^{-2t}a^2d,\qquad
u_0=w(\cdot,0),\qquad f=\partial_tw-\Delta w+L .
\]
The field \(b\) is divergence-free and tangent to the circles of constant \(r\), so \((b\cdot\nabla)b=d\). Consequently \(w\) is divergence-free and \(\operatorname{div}(w\otimes w)=L(1+\cos(10x))\). The spatial factors are Schwartz and the time factors decay exponentially with every derivative, giving the required data decay and smoothness.

The spectral radii of \(w,L\) are at most \(\sqrt{6^2+1}\) and \(\sqrt{2^2+2^2}\), respectively. In contrast, \(L\cos(10x)\) has \(|\xi_1|\ge8\) and \(|\xi_\perp|\le2\). Thus \(w\) solves the radius-seven projected equation exactly, the initial tail vanishes, and
\[
R_7=-\Pi[L\cos(10x)].
\]
The vector before projection has zero first component. Orthogonal projection onto \(\xi^\perp\) therefore retains at least \(\xi_1^2/|\xi|^2\ge64/68=16/17\) of its squared length, pointwise in frequency.

**Slab count and budget.** Fix a valid bilinear \(L^5\) Duhamel constant \(K\ge7200\), and let \(S\) be the infinite-horizon \(L^5\) norm of \(w\) at \(A=1\). Exact integration gives
\[
S^5=\frac{16}{75\pi}\|a\|_5^5\|b\|_5^5,\qquad
\|L\cos(10x)\|_{L^2([0,2H]\times\mathbb R^3)}^2
=\frac{1-e^{-8H}}{32}A^4\|a^2\|_2^2\|d\|_2^2.
\]
The spatial averaging is exact: \(a^5,a^4\) have spectral radii at most \(5,4\), whereas the first nonconstant harmonics of \(|\cos(5x)|^5,\cos^2(10x)\) are at \(10,20\). Their means are \(16/(15\pi)\) and \(1/2\).

Using \(|x|\le1\) and the annulus \(1\le r\le2\) in the formula for \(S\) gives \(S^5\ge1/800>(1/4)^5\). Integrating the upper bound on \(F^4\), splitting at \(r=3\), gives \(\|a^2\|_2^2\le48/7<9\) and \(\|d\|_2^2\le81\pi<18^2\). Set \(A=17/(128KS)\), so \(AK\le17/32\). For \(W=\|w\|_{L^5([0,2H]\times\mathbb R^3)}\),
\[
(8KW)^5=(17/16)^5(1-e^{-10H})\in(1,2)
\]
because \(e^{10H}\ge11\). Two equal-fifth-mass slabs therefore suffice, and one does not. Taking \(\delta_7=3\|R_7\|_2/\sqrt7\), the full residual bound gives
\[
32K\delta_7
\le \frac{32}{7200}\frac32\frac{54}{5}\left(\frac{17}{32}\right)^2
=\frac{2601}{128000}.
\]

To replay the certificate, take error radii \(r_1=2\delta_7,\ r_2=4\delta_7\). Each slab has \(K\|w\|_{5,I_j}\le1/8\) and \(Kr_j\le1/8\). Its nonlinear error contribution, including its effect on later times, is at most \((2K\|w\|_{5,I_j}+Kr_j)r_j\le r_j/2\); its local Lipschitz factor is at most \(2K(\|w\|_{5,I_j}+r_j)\le1/2\). The first slab starts with defect \(\delta_7=r_1/2\); the second receives at most \(\delta_7+r_1/2=r_2/2\). Both contractions close through \(2H\).

**Verification and limit.** The exact computations in turns 5 and 7 passed. Lean reported no declaration errors for `pulse_cutoff_two_slab_budget` (turn 1), `cutoff_gamma_scaled`, `cutoff_heat_mass`, `cutoff_heat_norm` (turn 4), or `radius_seven_packet_certificate` (turn 6); their proof texts are in those turns. None was a clean combined run: the prepended library passed `hmajor` where `eLpNorm_mono_ae` expected a measurability argument.

For arbitrary data, neither the projected convective residual nor the trial’s slab count is controlled by this construction. Even \(\delta_N\to0\) would not imply \(8K\,2^{m_N}\delta_N\le1\) without a rate relative to \(m_N\). The test works for individual trajectories; no argument here shows it must pass for every datum, or that failure implies breakdown.
