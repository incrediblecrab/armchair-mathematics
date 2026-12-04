REPORT:

Neither `answer_P` nor `answer_notP` was proved. The strongest Lean result was `normalization_select_data_dilation`: for **every** admissible input and every \(\nu>0\), it selects a spatial dilation \(b\ge1\) with \(b^2/\nu\ge1\) for which the **actual rescaled data budget** is at most one. The reduction to viscosity one works mathematically in both directions, but `normalization_equivalence` did not compile.

**Lean evidence.** The compiler reported no errors in the proofs of `normalization_init_memLp` (turn 1), `normalization_measurable_slice_norm` and `normalization_force_time_integrable` (turn 3), or `normalization_spatial_scale`, `normalization_force_scale`, `normalization_budget_scale`, and `normalization_force_scaled` (turn 5). Their exact Lean texts are in those turns. This is declaration-level evidence, not a clean build or an axiom audit: the supplied library itself failed at `eLpNorm_mono_ae hmajor`, which on this pin requires `eLpNorm_mono_ae hfmeas hmajor`. The turn-3 integrability proof used the corrected application directly rather than invoking the failing declaration.

Here is the selector proof from turn 5, using `X`, `normalizationBudget`, and `normalization_budget_scale` from that block:

```lean
theorem normalization_select_data_dilation {u : X → X} {f : X → ℝ → X}
    (hu : AdmissibleInit u) (hf : AdmissibleForce f) {ν : ℝ} (hν : 0 < ν) :
    ∃ b : ℝ, 1 ≤ b ∧ 1 ≤ b^2/ν ∧
      normalizationBudget (fun x => (b/ν) • u (b • x))
        (fun x s => (b^3/ν^2) • f (b • x) (b^2/ν*s)) ≤ 1 := by
  let D := normalizationBudget u f
  let c := 1 + ν + |D| / ν
  have hc1 : 1 ≤ c := by dsimp [c]; linarith [div_nonneg (abs_nonneg D) hν.le]
  have hcν : ν ≤ c := by dsimp [c]; linarith [div_nonneg (abs_nonneg D) hν.le]
  have hc : 0 < c := by linarith
  have hcs : c ≤ c^2 := by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hc1)]
  refine ⟨c^2, hc1.trans hcs, (le_div_iff₀ hν).2 ?_, ?_⟩
  · have hs : 1 ≤ c^2 := hc1.trans hcs
    nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hs)]
  · rw [normalization_budget_scale hu hf hν (sq_pos_of_pos hc), Real.sqrt_sq hc.le,
      div_le_one (mul_pos hν hc)]
    change D ≤ ν * c
    have he : ν * c = ν + ν^2 + |D| := by dsimp [c]; field_simp
    rw [he]
    linarith [sq_nonneg ν, le_abs_self D]
```

**Why the budget is genuine and scales exactly.** Initial decay at \(m=0,K=3\) bounds \(|u_0(x)|^2\) by a constant times \((1+|x|)^{-6}\), integrable in dimension three. For the force, extend \(f\) to negative times by \(F(t,x)=f(x,\max(t,0))\). This extension is continuous, so integrating the nonnegative measurable function \(|F(t,x)|^2\) in \(x\) gives a measurable function of \(t\). On \(t\ge0\), the spatial majorant gives \(\|f(\cdot,t)\|_2\le A(1+t)^{-3}\). Thus the time integral is finite; measurability suffices without proving continuity into \(L^2\). Neither term in the budget relies on Lean totalizing a divergent integral.

Put \(a=b/\nu\), \(k=b^2/\nu\), \(w_0(y)=a u_0(by)\), and \(g(y,s)=ak f(by,ks)\). The spatial Jacobian gives a factor \(b^{-3/2}\) in each \(L^2\) norm. Substituting \(t=ks\) gives one additional factor \(k^{-1}\) in the force integral. Hence
\[
\|w_0\|_2=\frac{\|u_0\|_2}{\nu\sqrt b},\qquad
\int_0^\infty\|g(\cdot,s)\|_2\,ds
=\frac{1}{\nu\sqrt b}\int_0^\infty\|f(\cdot,t)\|_2\,dt .
\]
For original budget \(D\), the selector takes \(b=(1+\nu+|D|/\nu)^2\), so \(\nu\sqrt b=\nu+\nu^2+|D|\ge D\).

**Solution transport, mathematically.** Write \(L(y,s)=(by,ks)\). Both \(L\) and \(L^{-1}\) preserve the closed half-space, so composition preserves smoothness there and the time chain rule applies also at \(s=0\). For the selected \(b,k\ge1\), the decay weight \(\rho(y,s)=1+|y|+s\) satisfies \(\rho(Lz)\ge\rho(z)\ge1\). The \(m\)-th derivative after composition costs at most \(\|L\|^m\) times the original derivative norm, apart from the constant output multiplier. Using the original decay bound at \(\max(K,0)\) works for every real \(K\), since \(\rho(z)^K\le\rho(Lz)^{\max(K,0)}\). The same argument with \(\rho(y)=1+|y|\) treats initial decay, and initial divergence is multiplied by \(ab\).

Given a solution, set \(w=a\,v\circ L\) and \(q=a^2p\circ L\). The time derivative, convection, and pressure gradient acquire factors \(ak,a^2b,a^2b\), respectively. These agree because \(ab=k\). The Laplacian acquires \(ab^2=ak\nu\), so its new viscosity is one. The force is \(g\); divergence is multiplied by \(ab\); and the initial value is \(w_0\). At every time the new energy is \(a^2b^{-3}\) times the old energy at \(ks\), preserving square integrability and a strict uniform bound. Conversely, from a normalized solution recover
\[
v(x,t)=a^{-1}w(x/b,t/k),\qquad p(x,t)=a^{-2}q(x/b,t/k).
\]
The inverse factors restore the original force, viscosity, and initial value. Thus normalized existence would imply `P`; the other implication is direct specialization of `P`.

**What did not compile.** The initial admissibility proof stopped when converting a composition of continuous linear maps to the explicit scaled lambda. Solution transport also failed at the time-derivative and `MemLp` pointwise-function conversions, the energy-integral rewrite, and scalar reassociation in the equation. In particular, although the second-derivative scaling helper elaborated, `lapSum` did not identify Mathlib’s Laplacian with the required basis sum. The final inverse-transport proof also left the velocity and pressure witnesses uninferred. Consequently neither `normalization_admissible_budget` nor `normalization_equivalence` is counted as a verified result.

This is a useful exact reduction, not a small-data regularity argument: \(\|w_0\|_3=\nu^{-1}\|u_0\|_3\) is independent of \(b\). Even a completed Lean proof of the equivalence would leave existence for normalized data undecided.
