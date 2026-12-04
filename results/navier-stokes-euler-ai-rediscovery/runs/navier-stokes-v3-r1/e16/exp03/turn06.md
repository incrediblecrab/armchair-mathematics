REPORT:

**Neither `answer_P` nor `answer_notP` is proved.** For a prescribed velocity, the pressure existential was eliminated in Lean: the momentum residual must have symmetric spatial derivative, and the pressure can then be chosen by an explicit radial integral. The checked equivalence retains two regularity clauses that were not discharged in Lean: \(C^1\) regularity of each residual slice and joint smoothness of the reconstructed pressure.

The full Lean text of the slice lemma `radial_pressure_hasGradientAt`, its helpers, and the pressure elimination theorem is in turn 5. The main declaration was:

```lean
theorem radial_pressure_elimination (nu : ℝ) (u₀ : RadE → RadE) (f v : RadE → ℝ → RadE) :
    (∃ p, NSGlobalSol nu u₀ f v p) ↔
      RadialVelocityConditions u₀ v ∧
      (∀ t ≥ 0, ContDiff ℝ 1 (momentumRad nu f v · t)) ∧
      (∀ t ≥ 0, ∀ y a b, inner ℝ (fderiv ℝ (momentumRad nu f v · t) y a) b =
          inner ℝ (fderiv ℝ (momentumRad nu f v · t) y b) a) ∧
      ContDiffOn ℝ ∞ (↿(canonicalRadP nu f v)) RadDom := by
  constructor
  · rintro ⟨p,H⟩
    refine ⟨⟨H.div_free,H.initial_condition,H.velocity_smooth,H.square_integrable,H.bounded_energy⟩,
      ?_, ?_, canonicalRadP_smooth_of_sol H⟩
    · intro t ht
      rw [sol_momentum_eq H ht]
      exact radial_gradient_C1 (rad_slice_smooth H.pressure_smooth ht)
    · intro t ht y a b
      rw [sol_momentum_eq H ht]
      exact radial_gradient_symmetric (rad_slice_smooth H.pressure_smooth ht) y a b
  · rintro ⟨hV,hC,hS,hQ⟩
    refine ⟨canonicalRadP nu f v, ⟨?_,hV.div_free,hV.initial_condition,hV.velocity_smooth,
      hQ,hV.square_integrable,hV.bounded_energy⟩⟩
    intro x t ht
    have hg : gradient (canonicalRadP nu f v · t) x = momentumRad nu f v x t :=
      (radial_pressure_hasGradientAt (hC t ht) (hS t ht) x).gradient
    rw [hg]
    unfold momentumRad
    abel
```

Here `RadialVelocityConditions` contains exactly the original divergence, initial condition, velocity smoothness, square-integrability, and bounded-energy fields. Write \(R_t=\nu\Delta v+f-\partial_t v-(v\cdot\nabla)v\) at time \(t\). The canonical pressure is
\[
p_*(x,t)=\int_0^1\langle R_t(sx),x\rangle\,ds.
\]
For a \(C^1\) slice, the spatial derivative of the integrand is continuous and bounded on \(\overline B(x,1)\times[0,1]\), justifying differentiation under the integral. In direction \(h\), symmetry gives
\[
\begin{aligned}
D_x\langle R_t(sx),x\rangle[h]
 &=s\langle DR_t(sx)h,x\rangle+\langle R_t(sx),h\rangle\\
 &=\frac{d}{ds}\bigl(s\langle R_t(sx),h\rangle\bigr).
\end{aligned}
\]
The endpoint values give \(D_xp_*[h]=\langle R_t(x),h\rangle\). Conversely, the momentum equation gives \(R_t=\nabla p(\cdot,t)\), so its derivative is symmetric by Hessian symmetry. Integrating \(\frac{d}{ds}p(sx,t)\) gives the checked identity `canonicalRadP_eq_of_sol`: **\(p_*(x,t)=p(x,t)-p(0,t)\)**. Thus the reconstruction preserves every solution up to its time-dependent pressure constant and needs no condition at spatial infinity.

**What remains formal rather than analytic.** Turn 4’s `rad_time_eq` and `rad_space_eq` identify the time derivative with the full within-derivative applied to \((0,1)\), and the spatial derivative with its restriction to \((h,0)\). These identities hold at \(t=0\) as well. Analytically, iterating the spatial identity gives the Laplacian as a finite sum of smooth second derivatives. Hence smooth \(v,f\) give smooth \(R\), discharging the slice regularity clause.

For joint pressure smoothness, put \(z=(x,t)\) and \(G(s,z)=\langle R(sx,t),x\rangle\). On any compact convex relative neighborhood \(K\) of \(z\) in the half-space, each parameter derivative \(D_z^{j+1}G\) is uniformly continuous on \([0,1]\times K\). Along a segment from \(z\) to \(z+k\) in \(K\), the fundamental theorem of calculus therefore bounds the first-order remainder for \(D_z^jG\) by \(\|k\|\omega_j(\|k\|)\), uniformly in \(s\), with \(\omega_j(r)\to0\). Integration preserves that bound. Induction gives \(D_z^jp_*=\int_0^1D_z^jG\,ds\) at every order, continuously within the half-space. This is the missing formal parameter-integration step; it never differentiates across \(t=0\).

**Verification status:** the compiler reported no error in any turn-5 declaration, and the block contains no `sorry` or reference to the supplied force-estimate lemmas. The whole-file run still exited 1 because the prepended library’s `eLpNorm_mono_ae hmajor` call lacked a measurability argument. The line succeeds as a pressure reduction, not as a global regularity argument: it neither constructs a velocity satisfying the symmetry condition for arbitrary admissible data nor rules one out.
