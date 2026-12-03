REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The energy identity selects the spatial exponent \(b=1/2\), but it does not rule out a shrinking profile.** Combined with the stated Fourier restart bound, it requires
\[
\tfrac12\le a<\tfrac34,\qquad
\nu D_U=(\tfrac34-a)E_U,\qquad
4\nu D_U\le E_U.
\]
It also forces the spatially integrated force work to be **exactly zero** for all \(t\) sufficiently close to \(T\) from below, not merely small. This does not imply that the force vanishes.

**Derivation.** Let \(s=T-t\), \(v(x,t)=s^{-a}U((x-x_0)/s^b)\), with \(a,b>0\) and \(U\) nonzero, divergence-free and Schwartz. Write \(E_U=\int |U|^2\) and \(D_U=\int |\nabla U|^2\). Both are positive: if \(D_U=0\), continuity gives \(\nabla U=0\) everywhere, and a constant Schwartz field must be zero.

1. The substitution \(x=x_0+s^b y\) gives \(E(t)=s^{3b-2a}E_U\) and \(D(t)=s^{b-2a}D_U\); each spatial derivative contributes \(s^{-b}\). Admissible force decay at order and exponent zero gives a uniform bound \(M\) on \(|f|\). Thus the work \(J(s)=\int v(x,T-s)\cdot f(x,T-s)\,dx\) satisfies \(|J(s)|\le M\|U\|_1s^{3b-a}\).
2. If this exact profile solves the momentum equation, taking its inner product with \(v\) and integrating gives \(E'=-2\nu D+2J\). Here the integration by parts is justified specifically for the profile: the convection term is the integral of \(\operatorname{div}(|v|^2v/2)\), and viscosity gives \(-D\). The equation expresses \(\nabla p\) as a sum of rapidly decreasing fields on each fixed slice, so \(p\) grows at most linearly and the flux of \(pv\) at infinity vanishes. Differentiation under the integral is justified locally at each \(t<T\), since \(s\) stays bounded away from zero there and \(v,\partial_t v\) have a common rapidly decreasing spatial majorant.
3. Differentiating the energy formula and multiplying the identity by \(s^{2a-b}\) gives
   \[
   (3b-2a)E_U s^{2b-1}=2\nu D_U-2s^{2a-b}J(s).
   \]
   The last term is \(O(s^{a+2b})\), so the left side has the positive finite limit \(2\nu D_U\). A constant times \(s^{2b-1}\) has such a limit only if \(2b-1=0\). Its coefficient must then equal the limit. This gives \(\nu D_U=(3/4-a)E_U>0\); substituting back into the *exact* identity gives \(J(s)=0\) wherever that identity holds.
4. The Fourier norm of the profile is \(s^{-a}W(U)\): translation changes only the Fourier phase, and dilation cancels in the Fourier \(L^1\) norm. The stated restart lower bound therefore requires \(s^{1/2-a}W(U)\) to stay bounded below by a positive constant. This excludes \(a<1/2\).

**Lean result.** Turn 8 compiled `ProfileIntegrals.energy_formula`, `energy_hasDerivAt`, `dissipation_formula`, `profile_work_bound` and `balance_of_energy_identity`. The last theorem takes the energy identity as a hypothesis; the integration-by-parts argument in step 2 was not formalized. Turn 4 compiled the following conclusion without `sorry`, using the helper proofs in that same block:

```lean
theorem energy_restart_screen {a b E D ν C W c : ℝ} {work : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hE : 0 < E) (hD : 0 < D) (hν : 0 < ν)
    (hid : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (3*b-2*a)*E*s^(3*b-2*a-1) = 2*(ν*D)*s^(b-2*a) - 2*work s)
    (hw : ∀ᶠ s in 𝓝[>] (0 : ℝ), |work s| ≤ C*s^(3*b-a))
    (hc : 0 < c)
    (hr : ∀ᶠ s in 𝓝[>] (0 : ℝ), c ≤ s^(1/2 : ℝ) * (s^(-a)*W)) :
    b = 1/2 ∧ 1/2 ≤ a ∧ a < 3/4 ∧ ν*D = (3/4-a)*E ∧ 4*(ν*D) ≤ E ∧
      (∀ᶠ s in 𝓝[>] (0 : ℝ), work s = 0) := by
  obtain ⟨hb', ha', hk⟩ := select_rate ha hb hE (mul_pos hν hD)
    (normalize_energy_identity hid hw)
  have hlo := restart_lower hc hr
  have hexp : 3*b-2*a-1 = b-2*a := by linarith only [hb']
  have hzero : ∀ᶠ s in 𝓝[>] (0 : ℝ), work s = 0 := by
    filter_upwards [hid] with s hs
    rw [hexp, hk] at hs
    linarith only [hs]
  rw [hb'] at hk
  have hDE : ν*D = (3/4-a)*E := by linarith only [hk]
  refine ⟨hb', hlo, ha', hDE, ?_, hzero⟩
  nlinarith only [hDE, mul_nonneg (sub_nonneg.mpr hlo) hE.le]
```

**Why this line stops here.** Every \(a\in[1/2,3/4)\) is compatible with the unforced *scalar energy identity*. Indeed, set \(k=3/4-a\), \(R=\sqrt{\nu D_U/(kE_U)}\), and \(V(x)=U(x/R)\). Then \(E_V=R^3E_U\) and \(D_V=RD_U\), so \(\nu D_V=kE_V\). For \(b=1/2\), the time powers in \(E'\) and \(D\) coincide, hence the identity holds for this rescaled shape at every \(t<T\). Multiplying \(V\) by a constant preserves the identity and can meet any prescribed positive restart lower bound at \(a=1/2\). This is an analytic sharpness argument, **not** a construction of a Navier–Stokes solution. Its turn-9 Lean formalization did not compile: a let-bound profile was introduced where a real time variable was expected, and a rewrite of \(1\) as \(\exp(0)\) also changed the exponent in the restart inequality. The energy identity thus gives a necessary rate, but no contradiction even within the fixed-shape class, and no continuation result for general solutions.
