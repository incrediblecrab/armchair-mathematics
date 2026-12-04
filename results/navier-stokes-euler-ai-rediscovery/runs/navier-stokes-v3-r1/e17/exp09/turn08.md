REPORT:

Neither `answer_P` nor `answer_notP` is proved. The Poisson bracket is exactly a weighted average of the squared angle sine. It controls the annular angular integral, and the very fine and coarse scales can be bounded separately. The remaining gap is a **time estimate at intermediate scales**. A family of smooth admissible snapshots rules out closing that gap by a uniform instantaneous bound of the form \(\delta\|\nabla\omega\|_2^2+C\|\omega\|_2^2(1+\|\omega\|_2^2)\) for the angular majorant.

**Exact bracket and annular estimate.** Fix a smooth rapidly decaying snapshot. Write \(a=|\omega|\mathbf1_{|\omega|>1}\), and let \(n\) be the unit vorticity direction, chosen arbitrarily where \(\omega=0\). At scale \(\ell>0\) and center \(z\), put
\[
 P_s(h)=\frac{s}{\pi^2(s^2+|h|^2)^2},\qquad
 d\mu_j^z(x)=P_\ell(z-x)a(x)^j\,dx,\qquad
 M_j=\int d\mu_j^z,\quad Q_j=\int n\otimes n\,d\mu_j^z.
\]
Let \(F=M_2M_1\) and \(D=F-\operatorname{tr}(Q_2Q_1)\). Then
\[
 D(z)=\iint \bigl(1-(n(x)\cdot n(y))^2\bigr)\,d\mu_2^z(x)d\mu_1^z(y).
\]
Indeed, expanding the squared dot product gives \(\sum_{i,j}(n_i n_j)(x)(n_i n_j)(y)\); integrating each factor gives the trace because \(Q_1\) is symmetric. Thus \(0\le D\le F\), and where \(F>0\), \(D/F\) is the mean squared sine under the normalized product measure. Cauchy–Schwarz bounds the *unnormalized* integral of the sine by \(\sqrt{FD}\), including when either mass vanishes.

Let \(J_\ell\) be the double integral of \(a(x)^2a(y)|n(x)\times n(y)|/|x-y|^3\) over \(\ell<|x-y|\le2\ell\). Then
\[
 J_\ell\le C_0 T_\ell,\qquad
 C_0=\frac{25\pi^2}{2},\qquad T_\ell=\int\sqrt{F(z)D(z)}\,dz.
\]
For \(u=|x-y|/\ell\in[1,2]\), the ratio \(|x-y|^{-3}/P_{2\ell}(x-y)\) is \((\pi^2/2)(4+u^2)^2/u^3\), decreasing from \(C_0\). After this comparison one can drop the annulus indicator by nonnegativity. The Poisson multiplier is \(e^{-s|\xi|}\), so \(P_{2\ell}=P_\ell*P_\ell\). Tonelli now gives precisely the two measures above at each \(z\), where the sine estimate applies.

**Which scales are controlled.** Put \(Z=\|\omega\|_2^2\), \(G=\|\nabla\omega\|_2^2\), and \(U=\|\omega\|_3\). On coarse scales,
\[
 T_\ell\le\int F=\int a^2(P_{2\ell}*a)
 \le Z^{3/2}\|P_{2\ell}\|_2
 =\frac{Z^{3/2}}{8\pi\ell^{3/2}}.
\]
The norm follows from \(\|P_{2\ell}\|_2^2=P_{4\ell}(0)\). Hence if \(L^3(1+Z)^2\ge Z\), summing at \(\ell=2^jL\), \(j\ge0\), gives \(\sum_jT_{2^jL}/(1+Z)\le Z/(4\pi)\).

On fine scales the useful cancellation is
\[
 a(x)^2a(y)\bigl(1-(n(x)\cdot n(y))^2\bigr)
 \le a(x)|\omega(x)-\omega(y)|^2.
\]
When both magnitudes \(r,s\) exceed one, subtracting the left side from the right and dividing by \(r\) gives \((r-s)^2+rs(1-n(x)\cdot n(y))^2\). Otherwise the left side vanishes. Integrating in \(z\) and applying Hölder therefore gives
\[
 \int D\le U\int P_{2\ell}(h)\|\omega(\cdot+h)-\omega\|_3^2\,dh
 \le 4S^2\ell U G.
\]
Here \(S\) is the \(\dot H^{1/2}\to L^3\) Sobolev constant: after applying that embedding to the increment, the averaged squared Fourier multiplier is \(2|\xi|(1-e^{-2\ell|\xi|})\le4\ell|\xi|^2\). Also \(\int F\le U^3\) by Hölder and Poisson \(L^3\)-contraction. Cauchy–Schwarz in \(z\) gives \(T_\ell\le2S\sqrt{\ell}\,U^2\sqrt G\). Since \(U^2\le\|\omega\|_2\|\omega\|_6\le S_1\sqrt{ZG}\), setting \(K=2SS_1\) yields
\[
 \sum_{j\ge0}T_{2^{-j}L}\le\delta G
 \quad\text{if}\quad 16K^2LZ\le\delta^2,
\]
using \(\sum_{j\ge0}2^{-j/2}<4\). For large \(Z\), the fine estimate thus reaches lengths of order \(Z^{-1}\), whereas the coarse estimate starts at order \(Z^{-1/3}\).

**Why the gap cannot be closed snapshot by snapshot with that budget.** Take centers \(3/2\) apart. Around center \(x_i\), take the compact velocity \(\tfrac12\chi_i(x)e_i\times(x-x_i)\), with \(e_1\perp e_2\) unit vectors and smooth radial cutoffs equal to one on balls of radius \(1/8\) and zero outside radius \(1/4\). Each velocity is divergence-free: the cutoff gradient is radial and perpendicular to the rotation, whose derivative has trace zero. Their sum \(u_*\) is admissible and has vorticity exactly \(e_i\) on the respective inner balls.

For \(u=A u_*\), \(A>1\), every pair from the first and second inner balls contributes sine one to \(J_1\), at distance between one and two. Thus \(T_1\ge J_1/C_0\ge cA^3\), with \(c=|B(0,1/8)|^2/(8C_0)>0\), whereas \(G=A^2G_*\). Choose \(A\) so \(cA^3>\delta A^2G_*\). For the dilates \(u_q(x)=q u(qx)\), the same ball pairs give \(T_{1/q}\ge q^3cA^3\): their vorticities acquire a factor \(q^2\), so they remain above the fixed cutoff. Meanwhile \(G_q=q^3A^2G_*\) and \(Z_q=qA^2Z_*\). Consequently \(T_{1/q}-\delta G_q>C Z_q(1+Z_q)\) for all sufficiently large dyadic \(q\), for any fixed \(C\). This is an obstruction for the **positive angular majorant**, not a lower bound on signed vortex stretching. It says nothing about how long such snapshots persist.

**Lean status.** The exact Lean proof texts are the turn 2 block for `annular_weighted_angle_identity` and `annular_kernel_domination`, turn 4 for `annular_sine_bound_of_bracket` and `annular_coarse_mass_bound`, and turns 5–7 for the conditional tail, increment, fine-scale, and dilation lemmas. Those declarations reported no errors in those versions. No whole-file run passed: the prepended library calls `eLpNorm_mono_ae hmajor`, whereas the reported signature requires `eLpNorm_mono_ae hfmeas hmajor`. The Poisson/Sobolev application and the two-ball realization above are analytic arguments, not compiled PDE lemmas. No time-integrable bound for the intermediate-scale excess was obtained.
