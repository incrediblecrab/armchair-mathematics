REPORT:

Neither `answer_P` nor `answer_notP` is proved. The signed \(\dot H^{1/2}\) estimate **certifies one fixed nonzero solenoidal force perturbation for every sufficiently large \(R\)** in the proposed family. I also found a limitation: even for frequency-cutoff trials with residual tending to zero, the certificate using the *exact* worst-direction signed growth rate can fail by an exponentially growing factor.

**Signed estimate.** Write \(\Lambda=|D|\), let \(\mathbb P\) be the Leray projection, and define
\[
Q_w(z)=-\langle\Lambda z,(w\cdot\nabla)z+(z\cdot\nabla)w\rangle,\qquad
\gamma(w)=\sup_{\substack{z\ne0\\\operatorname{div}z=0}}
\frac{Q_w(z)}{\|z\|_{\dot H^{1/2}}^2},
\]
using smooth rapidly decreasing tests. Put \(A=\nabla w\), \(S_w=(A+A^\top)/2\). For smooth solenoidal trials,
\[
\gamma(w)\le \frac32\|S_w\|_{L^\infty_{\rm op}}
                 +\frac{C_6}{2}\|\nabla^2w\|_3,
\qquad \|h\|_6\le C_6\|\nabla h\|_2.
\]

To see this, take the Poisson extension \(Z(x,y)=e^{-y\Lambda}z(x)\). Fourier transformation gives
\[
\int_{y>0}|\nabla Z|^2=X,\qquad
\int_{y>0}|\nabla_x Z|^2=X/2,\qquad X=\|z\|_{\dot H^{1/2}}^2.
\]
Harmonicity and \(-\partial_yZ|_{y=0}=\Lambda z\) give \(\langle\Lambda z,B|_{y=0}\rangle=\int\nabla Z:\nabla B\). Take \(B=w\cdot\nabla_x Z+AZ\). The term \(\int w\cdot\nabla_x|\nabla Z|^2/2\) vanishes by incompressibility. The remaining transport term contracts \(S_w\) against the horizontal gradients, so costs at most \(\|S_w\|_\infty X/2\). Differentiating \(AZ\) on \(Z\) costs at most \(\|S_w\|_\infty X\); differentiating on \(A\) costs at most
\[
\|\nabla A\|_3\int_0^\infty\|Z(\cdot,y)\|_6\|\nabla_x Z(\cdot,y)\|_2\,dy
\le C_6\|\nabla A\|_3 X/2.
\]
In particular, adding constant transport changes \(Q_w\) by exactly zero.

**Bootstrap threshold.** For \(e=u-w\), put \(X=\|e\|_{\dot H^{1/2}}^2\), \(D=\|e\|_{\dot H^{3/2}}^2\), and
\[
\rho(t)=\|\mathbb P(f-w_t-(w\cdot\nabla)w+\nu\Delta w)\|_{\dot H^{-1/2}}.
\]
Testing the projected error equation by \(\Lambda e\) on a strong-solution interval gives
\[
\tfrac12 X'+\nu D\le \gamma(w)X+k\sqrt X\,D+\rho\sqrt D.
\]
Indeed, the cubic term is bounded by \(\|e\|_3\|\nabla e\|_3\|\Lambda e\|_3\le k\sqrt X D\) by \(\dot H^{1/2}\hookrightarrow L^3\); the residual estimate is Fourier Cauchy–Schwarz. Set \(b=\nu/(2k)\). While \(\sqrt X\le b\), Young's inequality yields \(X'+(\nu/2)D\le 2\gamma(w)X+2\rho^2/\nu\). Thus, writing \(G(s,t)=\int_s^t\gamma(w(\tau))\,d\tau\), the certificate is
\[
\boxed{\quad
\sup_t\left[e^{2G(0,t)}X(0)+\frac2\nu\int_0^t e^{2G(s,t)}\rho(s)^2\,ds\right]<b^2 .
\quad}
\]
At a first contact \(X(t)=b^2\), the integrating-factor inequality would give \(X(t)<b^2\), a contradiction. On any finite interval where the trial bound is integrable, the same differential inequality bounds \(\int D\). Since \(\|e\|_6^4\lesssim XD\), this gives the \(L_t^4L_x^6\) continuation criterion when the trial itself lies in that class.

**Large-\(R\) test.** Take nonzero smooth compactly supported \(a,W\), with \(a\) nonzero at positive times and \(W\) solenoidal. For \(w_R=a(t)W(x/R)\), set
\[
L=\|a\|_{L^1(0,\infty)}
  \left(\tfrac32\|S_W\|_\infty+\tfrac{C_6}{2}\|\nabla^2W\|_3\right).
\]
Both spatial norms in the growth bound scale as \(R^{-1}\): the Hessian contributes \(R^{-2}\) and the spatial \(L^3\) norm contributes \(R\). Hence \(G(s,t)\le L/R\), whereas \(\|w_R\|_{L^5_{t,x}}^5=R^3\|a\|_5^5\|W\|_5^5\).

Fix \(\nu>0\). Choose **one** smooth compactly supported nonzero solenoidal \(h\), normalized to \(\|h\|_{L_t^2\dot H_x^{-1/2}}=\nu^{3/2}/(4k)\). Use initial datum \(w_R(0)\) and force
\[
f_R=\partial_t w_R+(w_R\cdot\nabla)w_R-\nu\Delta w_R+h .
\]
These data are smooth and compactly supported. The initial error is zero and the projected residual is exactly \(h\), not a gradient annihilated by projection. The boxed quantity is at most \(e^{2L/R}b^2/2\), strictly below \(b^2\) for \(R>2L/\log 2\). Only the base force varies with \(R\); the perturbation does not.

**What is missing for cutoff trials.** The exact signed rate still detects strain:
\[
\gamma(w)\ \ge\ \tfrac12\sup_x
  \big(\lambda_{\max}(S_w(x))-\lambda_{\min}(S_w(x))\big).
\]
For the proof, take orthogonal unit vectors \(n,p\), choose \(c\) with \(n\times c=p\), and use the solenoidal packet
\[
z_N=(iN)^{-1}\operatorname{curl}\big(c\phi(x)e^{iNn\cdot x}\big)
    =e^{iNn\cdot x}h_N,\qquad h_N=p\phi+O_{H^2}(N^{-1})
\]
for real compactly supported smooth \(\phi\). Complex tests are legitimate because their real quadratic numerator and denominator split into the sums for their real and imaginary parts. After demodulation, \(\Lambda z_N= e^{iNn\cdot x}(Nh_N-i\partial_n h_N+O_{L^2}(N^{-1}))\), by \(0\le |Nn+\xi|-N-n\cdot\xi\le |\xi|^2/(2N)\). The \(Nz_N\) transport pairing has zero real part. In the next term, integration of \(-N(w\cdot n)\partial_n|h_N|^2/2\) gives \(N\partial_n(w\cdot n)|h_N|^2/2\) under the integral. The limiting signed quotient is therefore the \(\phi^2\)-weighted average of
\[
-p^\top S_wp-\tfrac12 n^\top S_wn.
\]
At a chosen point take \(p\) in the minimum eigendirection and \(n\) in the middle eigendirection. Since \(\operatorname{tr}S_w=0\), shrinking the support to that point gives the claimed half-diameter.

Consequently, consider zero data and zero force, and trials \(w_\lambda=\lambda^{-1/2}a(t)W(\lambda x)\), with \(a\ge0\) smooth, compactly supported away from zero, and equal to one on \([1,2]\). Choose a nonzero solenoidal Schwartz \(W\) with Fourier support in an annulus. Then \(\gamma(W)>0\): identically zero strain would imply \(\Delta W=2\operatorname{div}S_W=0\), impossible for this \(W\). Dilation in the defining quotient gives \(\gamma(w_\lambda)=a(t)\sqrt\lambda\,\gamma(W)\). Yet the time-derivative, quadratic and viscous residual terms in \(L_t^2\dot H_x^{-1/2}\) are respectively \(O(\lambda^{-5/2}),O(\lambda^{-2}),O(\lambda^{-1/2})\), since the spatial norm of \(F(\lambda\cdot)\) scales as \(\lambda^{-2}\). On the plateau the viscous term survives projection and dominates, so \(\rho(s)\gtrsim\lambda^{-1/2}\). At \(t=2\), integration over \(1\le s\le3/2\) alone makes the boxed expression at least a constant times \(\lambda^{-1}e^{\sqrt\lambda\,\gamma(W)}\).

Thus even **vanishing residual and zero initial mismatch do not suffice** for this signed certificate on arbitrary frequency-cutoff trials. These are not Galerkin solutions; the example does not rule out a better choice of trials. What is missing is control of the *residual-weighted amplification* for trials constructed from general admissible data, or control along the actual error direction rather than the worst test direction.

The estimates above are analytic, not Lean declarations. The submitted scalar absorption and integrating-factor proofs received no local errors, but the combined Lean run exited unsuccessfully at the supplied library's `eLpNorm_mono_ae hmajor` call, which expected a measurability argument first. No clean proof of either requested theorem resulted.
