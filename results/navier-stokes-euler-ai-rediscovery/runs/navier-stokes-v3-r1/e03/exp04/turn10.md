REPORT:
Neither `answer_P` nor `answer_notP` is proved. The line does establish a local obstruction without an exact ansatz: **if the rescaled velocities converge in \(C^3_{\mathrm{loc}}\) along a sequence, their rescaled vorticity drift converges along that same sequence to minus the curl of the profile residual.** For a nonzero divergence-free Schwartz limit, this drift is nonzero somewhere. If the velocities converge along the *whole* rescaled-time tail, no separate stationarity assumption is needed to exclude such a limit.

**Rescaled balance.** Fix \(T>0\) and \(x_0\). Write \(s=e^{-\tau}\), \(r=\sqrt{s}\), \(z=x_0+ry\), \(t=T-s\), and \(V(y,\tau)=r v(z,t)\). Define
\[
R_\nu(U)=\tfrac12(U+DU\,y)+DU\,U-\nu\Delta U .
\]
Since \(r'=-r/2\), \(z'=-ry/2\), and \(t'=s\), the chain rule gives
\[
\partial_\tau V=-\tfrac12(V+D_yV\,y)+r^3\partial_t v.
\]
Also \(D_yV\,V=r^3D_xv\,v\) and \(\Delta_yV=r^3\Delta_xv\). Substitution into the momentum equation and then taking spatial curl gives
\[
\partial_\tau\operatorname{curl}V+\operatorname{curl}R_\nu(V)
   =s^2(\operatorname{curl}_x f)(z,t).
\]
Indeed, the rescaled pressure term is \(-\nabla_y(sp(z,t))\), and the spatial derivative of \(r^3 f(z,t)\) supplies the fourth factor of \(r\). No pressure limit is taken.

Force admissibility at \(m=1,K=0\) gives \(\|D_x f(x,t)\|\le C\) uniformly for \(t\ge0\): restrict the space-time derivative to vectors \((a,0)\), whose product norm is \(\|a\|\). Thus the right side tends uniformly to zero. For the residual, put \(A=DU(y)\), \(B=D^2U(y)\). Direct differentiation gives
\[
DR_\nu(U)(y)a
 =\tfrac12(2Aa+B[a,y])+A(Aa)+B[a,U(y)]-\nu D(\Delta U)(y)a .
\]
Every term converges uniformly on each fixed ball under \(C^3_{\mathrm{loc}}\) convergence. Hence if \(V(\cdot,\tau_j)\to U\) there and \(\tau_j\to\infty\), then
\[
\partial_\tau\operatorname{curl}V(\cdot,\tau_j)
   \longrightarrow -\operatorname{curl}R_\nu(U)
   \quad\text{locally uniformly}.
\]

**Why the limiting residual detects every nonzero Schwartz profile.** Here is an analytic proof, not a Lean theorem from the run. Suppose \(U\) is divergence-free and Schwartz and \(\operatorname{curl}R_\nu(U)=0\), with \(\nu>0\). On \(\mathbb R^3\) write \(R_\nu(U)=-\nabla p\). Since \(\nabla p\) is Schwartz, \(p\) can be normalized to be Schwartz: integrating radially gives a limit on each ray, and the oscillation on the radius-\(R\) sphere is at most \(\pi R\sup_{|y|=R}|\nabla p|\), so these limits coincide. The radial tail then decays faster than any power.

Set \(b=U+y/2\), \(\widetilde p=p-|y|^2/8\). The profile equation becomes
\[
(b\cdot\nabla)b-\nu\Delta b=-\nabla\widetilde p,\qquad
\operatorname{div}b=3/2 .
\]
Taking divergence gives \(-\Delta\widetilde p=\sum_{ij}\partial_i b_j\,\partial_j b_i\). Dotting the equation with \(b\) and using this divergence identity gives, for \(H=\widetilde p+|b|^2/2=p+y\cdot U/2+|U|^2/2\),
\[
\nu\Delta H-b\cdot\nabla H
=\nu\Bigl(|Db|^2-\sum_{ij}\partial_i b_j\,\partial_j b_i\Bigr)
=\nu|\operatorname{curl}U|^2\ge0 .
\]
Since \(H\to0\) at infinity, the maximum principle on expanding balls gives \(H\le0\). But taking divergence in the original profile equation yields \(-\Delta p=\sum_{ij}\partial_i\partial_j(U_iU_j)\). Testing against \(|y|^2/2\) gives \(-3\int p=\int |U|^2\); integrating \(\operatorname{div}((|y|^2/2)U)\) gives \(\int y\cdot U=0\). All boundary terms vanish by Schwartz decay. Consequently \(\int H=\tfrac16\int|U|^2\), forcing \(U=0\).

**Compact families and full-time limits.** Use the scalar tests
\[
q_{y,a,b}(U)=b\cdot DR_\nu(U)(y)a-a\cdot DR_\nu(U)(y)b
\]
with \(a,b\) coordinate unit vectors. Each test is continuous in \(C^3_{\mathrm{loc}}\) by the displayed derivative formula. For each profile in a compact set \(K\) of nonzero divergence-free Schwartz profiles, some test is nonzero. Its absolute value stays above a positive threshold on an open neighborhood. A finite subcover therefore gives finitely many fixed tests, one ball containing their points, and one \(\delta>0\) such that at least one test exceeds \(\delta\) throughout an open neighborhood of \(K\). The scaled force eventually contributes less than \(\delta/2\) at all those tests simultaneously. Whenever a sufficiently late profile lies in that neighborhood, at least one tested vorticity drift has magnitude greater than \(\delta/2\).

For full-time convergence to one \(U\), fix a test and let \(g(\tau)\) be its scalar vorticity observation. Then \(g\) has a finite limit, while the balance gives \(g'(\tau)\to-q_{y,a,b}(U)\). By the mean value theorem \(g(\tau+1)-g(\tau)=g'(c_\tau)\) for some \(c_\tau\in(\tau,\tau+1)\). The left side tends to zero, so \(q_{y,a,b}(U)=0\). This works for every test and therefore excludes a nonzero Schwartz limit. The unit-interval argument does **not** apply to convergence only at isolated times.

**Lean status.** The exact helper proofs are in the Turn 5 and Turn 8 blocks; both returned exit code 0 without `sorry`. Turn 5 proves the force derivative bound, its scaled skew limit, and the following full-time conclusion in `Zoom`:
```lean
theorem full_limit_screen {f : X → ℝ → X} (hf : AdmissibleForce f)
    (a b : X) (z : ℝ → X) {t s g r : ℝ → ℝ} {τ₀ u q : ℝ}
    (ht : ∀ᶠ τ in atTop, 0 ≤ t τ) (hs : Tendsto s atTop (𝓝 0))
    (hbal : ∀ᶠ τ in atTop,
      deriv g τ + r τ = s τ ^ 2 * skew (fun x => f x (t τ)) (z τ) a b)
    (hg : ∀ τ, τ₀ < τ → DifferentiableAt ℝ g τ)
    (hu : Tendsto g atTop (𝓝 u)) (hq : Tendsto r atTop (𝓝 q)) :
    q = 0 := by
  have h := derivative_limit_zero hg hu
    (drift_limit hbal hq (scaled_force_skew_zero hf a b z ht hs))
  linarith
```
Turn 8 proves `ZoomWindow.zoom_vorticity_balance_at` **assuming the scalar physical vorticity balance**, and `compact_finite_tests` and `compact_drift` **assuming continuous, detecting tests**. It also proves `window_estimate`: if \(|g'+r|\le\eta\) and \(|r-q|\le\varepsilon\) throughout the interior of a window of length \(h>0\), the endpoint slope differs from \(-q\) by at most \(\eta+\varepsilon\). Turn 9 elaborated `residual_fderiv` and `probe_eq`, but `probeJet_continuous` failed at `fun_prop` with a typeclass timeout synthesizing `Add Jet`. Thus the concrete jet-limit block did not compile cleanly, and there is no checked end-to-end theorem deriving the profile exclusion from the formal momentum equation.

The line rules out a class of limiting behaviors, not a finite obstruction itself. The energy estimate supplies neither a nonzero Schwartz zoom limit nor times at which the vorticity drift vanishes while the profiles approach that limit. A trajectory can keep moving through a compact family; the finite-test result detects that motion rather than contradicting it. Without a reason that a finite obstruction must exhibit the excluded behavior, neither direction of `P` follows.
