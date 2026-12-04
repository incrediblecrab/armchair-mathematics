```lean
open Set Filter MeasureTheory
open scoped Topology

/-- A signed test for a material vorticity component `W` with production `R`.
The bound is strict for every nonzero test vanishing at the terminal time,
even if the test and its derivative both vanish near that time. -/
theorem riccati_signed_test_strict {s T : ℝ} (hst : s < T)
    {W R c ψ dψ B : ℝ → ℝ}
    (hW : ∀ r ∈ Icc s T, HasDerivAt W (R r) r)
    (hc : ContinuousOn c (Icc s T)) (hcpos : ∀ r ∈ Icc s T, 0 < c r)
    (hψ : ∀ r ∈ Icc s T, HasDerivAt ψ (dψ r) r)
    (hT : ψ T = 0) (hn : ∃ r ∈ Icc s T, ψ r ≠ 0)
    (hB : Continuous B)
    (hbudget : ∀ r ∈ Icc s T,
      (dψ r)^2 / c r + (ψ r)^2 * (c r * (W r)^2 - R r) ≤ B r) :
    (ψ s)^2 * W s < ∫ r in s..T, B r := by
  let Q := fun r : ℝ => ∫ z in s..r, B z
  let F := fun r : ℝ => (ψ r)^2 * W r + Q r
  let V := fun r : ℝ => 2 * ψ r * dψ r * W r + (ψ r)^2 * R r + B r
  have hQ (r : ℝ) : HasDerivAt Q (B r) r :=
    (hB.integral_hasStrictDerivAt s r).hasDerivAt
  have hF (r : ℝ) (hr : r ∈ Icc s T) : HasDerivAt F (V r) r := by
    have hd := (((hψ r hr).pow 2).mul (hW r hr)).add (hQ r)
    convert hd using 1 <;> first | rfl | (simp [V, F] <;> ring)
  have hfloor (r : ℝ) (hr : r ∈ Icc s T) :
      (dψ r + c r * ψ r * W r)^2 / c r ≤ V r := by
    calc
      _ = 2 * ψ r * dψ r * W r + (ψ r)^2 * R r +
          ((dψ r)^2 / c r + (ψ r)^2 * (c r * (W r)^2 - R r)) := by
            field_simp [(hcpos r hr).ne'] <;> ring
      _ ≤ _ := add_le_add_left (hbudget r hr) _
  have hm : MonotoneOn F (Icc s T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s T)
    · exact fun r hr => (hF r hr).continuousAt.continuousWithinAt
    · exact fun r hr => (hF r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hi := interior_subset hr
      rw [(hF r hi).deriv]
      exact (div_nonneg (sq_nonneg _) (hcpos r hi).le).trans (hfloor r hi)
  have hsI : s ∈ Icc s T := left_mem_Icc.mpr hst.le
  have hTI : T ∈ Icc s T := right_mem_Icc.mpr hst.le
  suffices hlt : F s < F T by simpa [F, Q, hT] using hlt
  by_contra! hle
  have hconst (r : ℝ) (hr : r ∈ Icc s T) : F r = F s :=
    le_antisymm ((hm hr hTI hr.2).trans hle) (hm hsI hr hr.1)
  have ode (r : ℝ) (hr : r ∈ interior (Icc s T)) :
      dψ r = -c r * W r * ψ r := by
    have hi := interior_subset hr
    have he : F =ᶠ[𝓝 r] (fun _ => F s) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hr] with y hy using hconst y hy
    have hz : HasDerivAt F 0 r := (hasDerivAt_const r (F s)).congr_of_eventuallyEq he
    have hv : V r = 0 := (hF r hi).unique hz
    have hf := hfloor r hi
    rw [hv] at hf
    have hsq : (dψ r + c r * ψ r * W r)^2 ≤ 0 := by
      simpa only [zero_mul] using (div_le_iff₀ (hcpos r hi)).mp hf
    have hlin : dψ r + c r * ψ r * W r = 0 := by
      simpa using le_antisymm hsq (sq_nonneg _)
    linear_combination hlin
  have hcw : ContinuousOn (fun r => c r * W r) (Icc s T) :=
    hc.mul (fun r hr => (hW r hr).continuousAt.continuousWithinAt)
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hcw).bddAbove
  have hKr (r : ℝ) (hr : r ∈ Icc s T) : c r * W r ≤ K := hK ⟨r, hr, rfl⟩
  let Z := fun r : ℝ => Real.exp ((2*K)*r) * (ψ r)^2
  have hZ (r : ℝ) (hr : r ∈ Icc s T) : HasDerivAt Z
      (Real.exp ((2*K)*r) * ((2*K)*(ψ r)^2 + 2*ψ r*dψ r)) r := by
    have ha : HasDerivAt (fun t : ℝ => (2*K)*t) (2*K) r := by
      simpa only [mul_one] using (hasDerivAt_id r).const_mul (2*K)
    have hp := ((Real.hasDerivAt_exp _).comp r ha).mul ((hψ r hr).pow 2)
    convert hp using 1 <;> first | rfl | (simp [Z, Function.comp_def] <;> ring)
  have hmZ : MonotoneOn Z (Icc s T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s T)
    · exact fun r hr => (hZ r hr).continuousAt.continuousWithinAt
    · exact fun r hr => (hZ r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hi := interior_subset hr
      rw [(hZ r hi).deriv, ode r hr]
      apply mul_nonneg (Real.exp_pos _).le
      calc
        0 ≤ (2 * (K - c r * W r)) * (ψ r)^2 :=
          mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hKr r hi))) (sq_nonneg _)
        _ = _ := by ring
  obtain ⟨r, hr, hne⟩ := hn
  have hp : 0 < Z r := mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hne)
  have hz : Z T = 0 := by simp [Z, hT]
  exact (not_lt_of_ge ((hmZ hr hTI hr.2).trans hz.le)) hp

/-- At the exact Riccati horizon, even a nonpositive *integrated* signed
loss is impossible. No pointwise sign on the loss is required. -/
theorem riccati_critical_signed_loss {s T c : ℝ} (hst : s < T) (hc : 0 < c)
    {W R B : ℝ → ℝ} (hW : ∀ r ∈ Icc s T, HasDerivAt W (R r) r)
    (hcrit : c * (T-s) * W s = 1) (hB : Continuous B)
    (hbound : ∀ r ∈ Icc s T, (T-r)^2 * (c * (W r)^2 - R r) ≤ B r) :
    0 < ∫ r in s..T, B r := by
  have hψ (r : ℝ) (_hr : r ∈ Icc s T) :
      HasDerivAt (fun y : ℝ => T-y) (-1) r := by
    simpa only [zero_sub] using (hasDerivAt_const r T).sub (hasDerivAt_id r)
  have hh := riccati_signed_test_strict hst hW
    (c := fun _ => c) continuousOn_const (fun _ _ => hc)
    hψ (sub_self T) ⟨s, left_mem_Icc.mpr hst.le, (sub_pos.mpr hst).ne'⟩
    (B := fun r => 1/c + B r) (continuous_const.add hB) (by
      intro r hr
      change (-1 : ℝ)^2 / c + (T-r)^2 * (c * (W r)^2 - R r) ≤ 1/c + B r
      calc
        _ = 1/c + (T-r)^2 * (c * (W r)^2 - R r) := by ring
        _ ≤ _ := add_le_add_left (hbound r hr) _)
  have hi : (∫ r in s..T, (1/c + B r)) = (T-s)/c + ∫ r in s..T, B r := by
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (hB.intervalIntegrable _ _), intervalIntegral.integral_const]
    simp [smul_eq_mul, div_eq_mul_inv]
  have he : (T-s)^2 * W s = (T-s)/c := by
    field_simp [hc.ne']
    linear_combination (T-s) * hcrit
  change (T-s)^2 * W s < ∫ r in s..T, (1/c + B r) at hh
  rw [hi, he] at hh
  linarith
```
