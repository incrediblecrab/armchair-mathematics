```lean
private theorem strain_integral_parabolic_rate {s t T : ℝ} (c : ℝ)
    (hst : s ≤ t) (htT : t < T) :
    IntervalIntegrable (fun r => c / (T - r)) volume s t ∧
      (∫ r in s..t, c / (T - r)) = c * Real.log ((T - s) / (T - t)) := by
  have hp (r : ℝ) (hr : r ∈ uIcc s t) : 0 < T - r := by
    rw [uIcc_of_le hst] at hr
    exact sub_pos.mpr (hr.2.trans_lt htT)
  have hc : ContinuousOn (fun r => c / (T - r)) (uIcc s t) := by
    intro r hr
    exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (hp r hr).ne').continuousWithinAt
  have hi := hc.intervalIntegrable (μ := volume)
  refine ⟨hi, ?_⟩
  have hd (r : ℝ) (hr : r ∈ uIcc s t) :
      HasDerivAt (fun z => (-c) * Real.log (T - z)) (c / (T - r)) r := by
    have h₁ : HasDerivAt (fun z : ℝ => T - z) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub T
    convert ((h₁.log (hp r hr).ne').const_mul (-c)) using 1 <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
    Real.log_div (sub_pos.mpr (hst.trans_lt htT)).ne' (sub_pos.mpr htT).ne']
  ring

private theorem strain_exceeds_subcritical_rate {s T K c : ℝ} {L : ℝ → ℝ}
    (hs : s < T) (hc : c < 1 / 4)
    (hi : ∀ t ∈ Ico s T, IntervalIntegrable L volume s t)
    (hbudget : ∀ t ∈ Ico s T,
      Real.log ((T - s) / (T - t)) / 4 - K ≤ ∫ r in s..t, L r) :
    ∃ r ∈ Ico s T, c / (T - r) < L r := by
  let A := (max K 0 + 1) / (1 / 4 - c)
  have hgap : 0 < 1 / 4 - c := sub_pos.mpr hc
  have hA : 0 < A := div_pos (by linarith [le_max_right K 0]) hgap
  have hAK : K < A * (1 / 4 - c) := by
    dsimp [A]
    rw [div_mul_cancel₀ _ hgap.ne']
    linarith [le_max_left K 0]
  let t := T - (T - s) / Real.exp A
  have hd : T - t = (T - s) / Real.exp A := by dsimp [t]; ring
  have hpos : 0 < T - s := sub_pos.mpr hs
  have hexp : 1 ≤ Real.exp A := by simpa using Real.exp_le_exp.mpr hA.le
  have ht : t ∈ Ico s T := by
    constructor
    · have h := div_le_self hpos.le hexp
      dsimp [t]
      linarith
    · exact sub_lt_self _ (div_pos hpos (Real.exp_pos A))
  have hlog : Real.log ((T - s) / (T - t)) = A := by
    rw [hd, div_div_eq_mul_div, mul_div_cancel_left₀ _ hpos.ne', Real.log_exp]
  by_contra! hsmall
  have hrate := strain_integral_parabolic_rate c ht.1 ht.2
  have hm := intervalIntegral.integral_mono_on ht.1 (hi t ht) hrate.1
    (fun r (hr : r ∈ Icc s t) => hsmall r ⟨hr.1, hr.2.trans_lt ht.2⟩)
  have hb := hbudget t ht
  rw [hrate.2, hlog] at hm
  rw [hlog] at hb
  nlinarith
```
