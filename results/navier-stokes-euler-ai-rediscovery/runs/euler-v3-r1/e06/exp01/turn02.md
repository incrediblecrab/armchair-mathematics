```lean
namespace VortexTube

theorem log_strength_cost {z d : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hz : ∀ s ∈ uIcc a b, 0 < z s)
    (hd : ContinuousOn d (uIcc a b))
    (hline : ∀ s ∈ uIcc a b, HasDerivAt z (-(d s) * z s) s) :
    (∫ s in a..b, d s) = Real.log (z a / z b) ∧
      |Real.log (z a / z b)| ≤ ∫ s in a..b, |d s| := by
  have hlog (s : ℝ) (hs : s ∈ uIcc a b) :
      HasDerivAt (fun y => Real.log (z y)) (-(d s)) s := by
    convert (hline s hs).log (hz s hs).ne' using 1 <;>
      field_simp [(hz s hs).ne']
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun s => Real.log (z s)) (f' := fun s => -(d s))
    hlog hd.neg.intervalIntegrable
  rw [intervalIntegral.integral_neg] at he
  have hid : (∫ s in a..b, d s) = Real.log (z a / z b) := by
    rw [Real.log_div (hz a left_mem_uIcc).ne' (hz b right_mem_uIcc).ne']
    linarith only [he]
  refine ⟨hid, ?_⟩
  rw [← hid, abs_le]
  have h₁ : (∫ s in a..b, d s) ≤ ∫ s in a..b, |d s| :=
    intervalIntegral.integral_mono_on hab hd.intervalIntegrable
      hd.abs.intervalIntegrable (fun s _ => le_abs_self (d s))
  have h₂ : (∫ s in a..b, -(d s)) ≤ ∫ s in a..b, |d s| :=
    intervalIntegral.integral_mono_on hab hd.neg.intervalIntegrable
      hd.abs.intervalIntegrable (fun s _ => neg_le_abs (d s))
  rw [intervalIntegral.integral_neg] at h₂
  exact ⟨by linarith only [h₂], h₁⟩

theorem far_end_lower_bound {z d : ℝ → ℝ} {a b B M : ℝ} (hab : a ≤ b)
    (hz : ∀ s ∈ uIcc a b, 0 < z s)
    (hd : ContinuousOn d (uIcc a b))
    (hline : ∀ s ∈ uIcc a b, HasDerivAt z (-(d s) * z s) s)
    (hpeak : M ≤ z a) (hcost : (∫ s in a..b, |d s|) ≤ B) :
    M / Real.exp B ≤ z b := by
  have h := (le_abs_self (Real.log (z a / z b))).trans
    ((log_strength_cost hab hz hd hline).2.trans hcost)
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_log (div_pos (hz a left_mem_uIcc) (hz b right_mem_uIcc))] at he
  apply (div_le_iff₀ (Real.exp_pos B)).2
  simpa only [mul_comm] using hpeak.trans ((div_le_iff₀ (hz b right_mem_uIcc)).1 he)

-- q is earlier arclength, so Cauchy transport gives final length ∫ z₁/z₀ dq.
-- d is the final div ξ times the change of arclength ds₁/dq.
theorem pulled_length_ratio {z₀ z₁ d : ℝ → ℝ} {L Ω B M : ℝ}
    (hL : 0 ≤ L) (hΩ : 0 < Ω) (hM : 0 ≤ M)
    (hc₀ : ContinuousOn z₀ (uIcc 0 L))
    (hz₀ : ∀ q ∈ uIcc 0 L, 0 < z₀ q ∧ z₀ q ≤ Ω)
    (hz₁ : ∀ q ∈ uIcc 0 L, 0 < z₁ q)
    (hd : ContinuousOn d (uIcc 0 L))
    (hline : ∀ q ∈ uIcc 0 L, HasDerivAt z₁ (-(d q) * z₁ q) q)
    (hpeak : M ≤ z₁ 0)
    (hcost : ∀ q ∈ Icc 0 L, (∫ s in 0..q, |d s|) ≤ B) :
    M / (Ω * Real.exp B) * L ≤ ∫ q in 0..L, z₁ q / z₀ q := by
  have hc₁ : ContinuousOn z₁ (uIcc 0 L) :=
    fun q hq => (hline q hq).continuousAt.continuousWithinAt
  have hc := hc₁.div hc₀ (fun q hq => (hz₀ q hq).1.ne')
  have hp (q : ℝ) (hq : q ∈ Icc 0 L) : M / (Ω * Real.exp B) ≤ z₁ q / z₀ q := by
    have hsub : uIcc 0 q ⊆ uIcc 0 L := by
      rw [uIcc_of_le hq.1, uIcc_of_le hL]
      exact Icc_subset_Icc le_rfl hq.2
    have hq' := hsub right_mem_uIcc
    have hend := far_end_lower_bound hq.1 (fun s hs => hz₁ s (hsub hs))
      (hd.mono hsub) (fun s hs => hline s (hsub hs)) hpeak (hcost q hq)
    apply (le_div_iff₀ (hz₀ q hq').1).2
    calc
      M / (Ω * Real.exp B) * z₀ q ≤ M / (Ω * Real.exp B) * Ω :=
        mul_le_mul_of_nonneg_left (hz₀ q hq').2 (by positivity)
      _ = M / Real.exp B := by field_simp
      _ ≤ z₁ q := hend
  have hi : (∫ _q in 0..L, M / (Ω * Real.exp B)) ≤ ∫ q in 0..L, z₁ q / z₀ q :=
    intervalIntegral.integral_mono_on hL intervalIntegrable_const hc.intervalIntegrable hp
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hi

end VortexTube
```
