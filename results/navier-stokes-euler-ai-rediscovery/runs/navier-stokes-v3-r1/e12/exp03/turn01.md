REPORT: Neither Lean target is proved. I obtained a necessary signed-transfer test on actual trajectories and a family of smooth two-helicity profiles that passes it, gains a positive amount on every dyadic slab after viscosity, and satisfies the unforced kinetic-energy balance. The family nevertheless cannot solve momentum with any admissible force: a specific Fourier interaction produces a solenoidal residual whose \(L^2\) norm diverges.

**Signed test on an actual slab.** Set viscosity to one and use the normalization in the question, so \(c=\sqrt{A(u)}\). On any part of a slab where \(c>0\), the critical-energy identity gives
\[
c_s=c^2S(U)-cD(U)+g,\qquad
g=\frac{\langle\Lambda^{1/2}u,\Lambda^{1/2}f\rangle}{n^2c}.
\]
Here \(|g|\le F/n^2\) on a finite time interval: the force decay bounds give uniform spatial \(L^2\) bounds for \(f,\nabla f\), and \(\|\Lambda^{1/2}f\|_2^2\le\|f\|_2\|\nabla f\|_2\).

Put \(h=1/c\). For **every** subinterval \([a,b]\subset[-1,-1/4]\), let \(w(s)=\exp(-\int_a^s D(U(r))\,dr)\). Then
\[
\int_a^b wS(U)\,ds=h(a)-w(b)h(b)-\int_a^b wgh^2\,ds.
\]
Indeed, \(h_s=Dh-S-gh^2\), so this is integration of \((wh)_s\). If \(H_n=\sup_{\rm slab}h\), the absolute value of the signed integral is at most \(H_n+(b-a)FH_n^2/n^2\), since both boundary quantities belong to \([0,H_n]\). Thus on a trajectory with \(A(t)\to\infty\) at the endpoint, the viscosity-weighted signed transfer of the **normalized** profiles must tend to zero uniformly over all subintervals. This does not force the log gain to vanish: that gain involves \(cS\), not \(S\).

**An exact positive-gain family.** With unitary Fourier transform, pairing the two inputs of repeated helicity before estimating gives, for \(q=-k-p\),
\[
S(V)=(2\pi)^{-3/2}\operatorname{Re}
\sum_{\sigma=\pm1}\sigma\iint |q|(|p|-|k|)
\det\big(\widehat V_\sigma(k),\widehat V_\sigma(p),
               \widehat V_{-\sigma}(q)\big)\,dk\,dp .
\]
This follows from \(S=2\int V\cdot(\Lambda V_+\times\Lambda V_-)\): interchanging \(k,p\) negates the determinant, and placing the singleton input last gives the minus sign when the repeated helicity is negative.

Take packet centers \(k_0=(3,0,0)\), \(p_0=(0,4,0)\), \(q_0=(-3,-4,0)\) with helicities \(+,+,-\). Write \(e_\xi\) for the normalized projection of \(e_3\) onto \(\xi^\perp\), and \(H_\sigma(\xi)=e_\xi+i\sigma\widehat\xi\times e_\xi\), where \(\widehat\xi=\xi/|\xi|\). The center polarizations are \((0,-i,1),(i,0,1),(4i/5,-3i/5,1)\). Their determinant is \(2/5\), so the signed paired multiplier including the determinant is exactly \(5(4-3)(2/5)=2\).

Use translates of one nonnegative smooth bump supported in a sufficiently small ball and positive near its center, multiply by these helical polarizations, and add conjugate reflected packets for reality. Put phase \(e^{i\theta}\) on the \(q_0\) packet and the conjugate phase on its reflection. The only contributing triples are permutations of the displayed triad and its negative: every other sum of three centers is separated from zero. The real part of the paired coefficient stays positive on the oriented packet triple by continuity. Consequently the real divergence-free Schwartz family has \(S(V_\theta)=S_*\cos\theta\), \(S_*>0\), after shifting the phase origin. All quadratic Fourier norms are independent of \(\theta\).

Fix \(0<\gamma<1/2\). Normalize \(A(V_\theta)=1\) by amplitude and then dilate \(V(x)\mapsto bV(bx)\) to arrange
\[
Z_0/E_0=(1-2\gamma)/4,\qquad
Z_0=\|\nabla V_\theta\|_2^2,\quad E_0=\|V_\theta\|_2^2.
\]
The dilation preserves \(A\) and multiplies \(Z_0/E_0\) by \(b^2\). Denote the resulting dissipation by \(D_0\) and the resulting transfer amplitude by \(S_*\). For \(0\le t<1\) put
\[
\lambda=(1-t)^{-1/2},\qquad c=C\lambda^\gamma,\qquad
u(x,t)=\lambda c\,V_{\theta(t)}(\lambda x),\qquad
\cos\theta(t)=\frac{D_0+\gamma/2}{cS_*},
\]
taking \(C\) large enough for a smooth choice of phase. Both helicities retain fixed positive dissipation fractions and fixed relative packet widths.

Now \(A(u)=c^2\), \(D(u)=\lambda^2c^2D_0\), and \(S(u)=\lambda^2c^3S_*\cos\theta\). Hence \(A'/2=S-D\) exactly. Also \(\|u\|_2^2=c^2E_0/\lambda\), so the chosen ratio gives \((\|u\|_2^2)'/2=-\lambda c^2 Z_0=-\|\nabla u\|_2^2\). On the slab \(t=1+s/n^2\) the signed difference is \(cS(U)-D(U)=\gamma/(2(-s))\). The exact log gain is therefore
\[
\log\frac{1+C^2(2n)^{2\gamma}}{1+C^2n^{2\gamma}}
\longrightarrow 2\gamma\log 2>0.
\]
There is no contradiction with the signed test: \(S(U)=(D_0+\gamma/2)/((-s)c)\) tends uniformly to zero.

**Where momentum fails.** Before the fixed dilation, inspect \(z=k_0-p_0=(3,-4,0)\), outside all velocity packets. Only the \(k_0,-p_0\) interaction and its interchange contribute there. Their summed convection symbol is
\[
i\big[4i\,\overline{H_+(p_0)}-3i\,H_+(k_0)\big],
\]
whose third component is \(-1\). Projection onto \(z^\perp\) leaves that component unchanged. For sufficiently small packets the projected symbol still has strictly negative real third component on the contributing pairs; their bump convolution is positive near \(z\). Neither input carries the variable phase. Thus, transporting the frequency region through the fixed dilation, there is a ball \(B\) disjoint from the velocity support on which the projected convection has a fixed \(L^2\) norm \(b_0>0\), independent of \(\theta\).

On \(\lambda B\) the time derivative and viscosity terms vanish, since even the differentiated velocity packets have support separated from this region. Pressure has no transverse component. Momentum would therefore require \(\|f(t)\|_2\ge b_0\lambda^{3/2}c^2\), by spatial scaling of convection. This diverges as \(t\uparrow1\), contrary to `force_slice_L2_bound`.

This rules out the packet family as a counterexample and shows why even the **signed**, viscosity-subtracted gain together with the kinetic-energy balance does not certify a cascade. What remains uncontrolled on actual trajectories is the feedback from the newly generated frequencies into later signed gains.
