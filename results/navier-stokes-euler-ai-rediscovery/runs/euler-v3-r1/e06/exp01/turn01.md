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
  have h₁ := intervalIntegral.integral_mono_on hab hd.intervalIntegrable
    hd.abs.intervalIntegrable (fun s _ => le_abs_self (d s))
  have h₂ := intervalIntegral.integral_mono_on hab hd.neg.intervalIntegrable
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

end VortexTube
```
