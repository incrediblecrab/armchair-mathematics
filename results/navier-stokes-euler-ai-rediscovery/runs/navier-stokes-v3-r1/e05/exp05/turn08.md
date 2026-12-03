REPORT:

Neither `answer_P` nor `answer_notP` is established. The pressure-free comparison does give the requested estimate, **including the initial slice**, without assuming an energy inequality, strong \(L^2\) continuity of the witness, or decay of its pressure. It also gives a quantitative obstruction: if two solutions separate, then at a single time a definite fraction of their difference must lie above an explicit frequency.

**Weak identity.** Let \(v\) be an `NSGlobalSol` witness and \(w\) the classical mild branch for the same data. Work on a compact interval \([a,b]\) of the branch’s smooth lifespan, and write
\[
z=v-w,\qquad g(r)=\|z(r)\|_2,\qquad
M=\sup_{a\le r\le b}\bigl(\|v(r)\|_2+\|w(r)\|_2\bigr).
\]
Here \(M<\infty\) by the witness’s `square_integrable` and `bounded_energy` fields and the branch’s \(L^2\) bound on compact lifespan intervals. The function \(g\) is measurable: its square is the increasing limit of the integrals of \(|z|^2\) over finite balls, each continuous in time. Thus \(g\) is time-integrable.

Take a smooth time-dependent solenoidal test \(\Phi\) whose spatial Fourier transform is smooth and supported in a fixed compact annulus. Set \(\psi=\operatorname{curl}(-\Delta)^{-1}\Phi\). Its multiplier is \(i\xi\times/|\xi|^2\), smooth on the annulus, and \(\operatorname{curl}\psi=\Phi\) because \(\xi\cdot\widehat\Phi=0\). For a smooth compact cutoff \(\eta\) equal to one near zero, use
\[
\Phi_L=\operatorname{curl}\bigl(\eta(\cdot/L)\psi\bigr).
\]
This test is compactly supported and **exactly** divergence-free for every \(L\). For \(q=v,w\), spatial integration by parts followed by time integration gives
\[
\langle q(t),\Phi_L(t)\rangle-\langle q(a),\Phi_L(a)\rangle
=\int_a^t\!\left[
 \langle q,\partial_r\Phi_L+\nu\Delta\Phi_L\rangle
 +\int(q\otimes q):\nabla\Phi_L\,dx
 +\langle f,\Phi_L\rangle\right]dr .
\]
The pressure term is zero before taking any limit. Compact support and smoothness up to the time boundary justify this calculation also at \(a=0\); the initial term is then the prescribed slice, not a presumed strong \(L^2\) trace.

Subtract the identities, so the force cancels. The annular tests and their time derivatives are uniformly Schwartz on the compact time interval. The cutoff errors in \(\Phi_L,\partial_r\Phi_L,\Delta\Phi_L\) therefore tend to zero in \(L^2_x\), and the error in \(\nabla\Phi_L\) tends to zero in \(L^\infty_x\), uniformly in time. These norms suffice: the linear terms pair against uniformly \(L^2\) velocities, and
\[
\|v\otimes v-w\otimes w\|_1
=\|z\otimes v+w\otimes z\|_1\le M g(r).
\]
This proves the subtracted identity with \(\Phi\) in place of \(\Phi_L\).

**Frequency estimate.** Suppose \(z(a)=0\), as holds at \(a=0\). Take \(\Phi(r)=e^{\nu(t-r)\Delta}\phi\) with terminal test supported in \(0<|\xi|<R\), away from zero. The linear time-integral term vanishes. With the Fourier convention in the research log, Cauchy–Schwarz and Plancherel give
\[
\|\nabla\Phi(r)\|_\infty
\le
\left(\int_{|\xi|\le R}|\xi|^2\,d\xi\right)^{1/2}
(2\pi)^{-3/2}\|\phi\|_2
=\frac{R^{5/2}}{\pi\sqrt{10}}\|\phi\|_2.
\]
Both velocity slices are distributionally divergence-free, hence so is their difference. Smooth solenoidal annular tests are dense in the solenoidal \(L^2\) subspace of the frequency ball: first discard neighborhoods of zero and the boundary sphere, approximate by smooth Fourier data there, then apply \(I-\xi\otimes\xi/|\xi|^2\), a smooth orthogonal projection there. Duality now gives, for every \(t\in[a,b]\) and \(R>0\),
\[
\boxed{\displaystyle
\|P_{\le R}z(t)\|_2\le C M R^{5/2}\int_a^t g(r)\,dr,\qquad
C=\frac1{\pi\sqrt{10}}.}
\]

If some fixed \(R\) captures a fraction \(\theta>0\) of \(g(t)\) throughout the interval, put \(H(t)=\int_a^t g\). Then \(H(a)=0\) and \(H'\le (CMR^{5/2}/\theta)H\) almost everywhere. Multiplication by the decreasing exponential integrating factor gives \(H=0\); the pointwise estimate and capture condition give \(g(t)=0\) at **every** time.

Conversely, if \(B=\sup_{[a,b]}g>0\), choose \(s\) with \(g(s)>B/2\). Since \(g(a)=0\), this \(s\) belongs to \((a,b]\). At that same \(s\), simultaneously for every \(R>0\),
\[
\|P_{\le R}z(s)\|_2\le 2CM(b-a)R^{5/2}g(s).
\]
In particular, for \(R_*=(4CM(b-a))^{-2/5}\), orthogonality gives
\(\|P_{>R_*}z(s)\|_2\ge\sqrt{3}\,g(s)/2\).

**Why this does not close the argument.** Even smoothness and the boxed inequality together do not imply fixed-fraction capture. To see this at the level of the estimate, choose a real solenoidal Schwartz field \(U\) of unit \(L^2\) norm supported in Fourier space on \(1<|\xi|<2\). For \(0<t\le1\) set
\[
g(t)=e^{-1/t},\quad
\lambda(t)=(2e/C)^{2/5}t^{-4/5},\quad
z(t,x)=g(t)\lambda(t)^{3/2}U(\lambda(t)x),
\qquad z(0,x)=0.
\]
The exponential dominates every power of \(1/t\), so this field is smooth up to zero, and \(\|z(t)\|_2=g(t)\le1\). For \(R\le\lambda(t)\) its low projection vanishes. For \(R>\lambda(t)\), integration over \([t/(1+t),t]\) gives \(\int_0^t g\ge t^2g(t)/(2e)\), hence \(CR^{5/2}\int_0^t g\ge g(t)\). Thus it obeys the boxed common-initial-slice estimate with \(M=1\) for **every** cutoff, yet is nonzero. This is not a PDE solution; it shows precisely why an additional consequence of the PDE is needed.

**Lean status.** The exact helper proof texts are in turn 3 (`PressureFree.witness_slice`, `pairing_bound`), turn 5 (`stress_test_bound`, `integrated_stress_test`, `fixed_cutoff_volterra` and their helpers), and turn 7 (`PressureFreeTime.witness_mild_distance_integrable`, `simultaneous_cutoff_escape` and their helpers). Lean reported no declaration errors for those versions. No submission compiled cleanly as a whole: the injected library’s line 126 used `eLpNorm_mono_ae hmajor`, whereas the printed signature calls for `eLpNorm_mono_ae hfmeas hmajor`. The cutoff identity and Fourier duality above are analytic arguments, not Lean-verified theorems. The line establishes conditional agreement, not unconditional witness–branch agreement or either answer to `Problem.P`.
