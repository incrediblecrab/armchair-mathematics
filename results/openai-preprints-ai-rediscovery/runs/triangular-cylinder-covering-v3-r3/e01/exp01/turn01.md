```lean
open Set
open scoped Interval

lemma slice_tent_lower {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc (-1 : ℝ) 1) f)
    (hl : 0 ≤ f (-1)) (hr : 0 ≤ f 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (1 - |t|) * f 0 ≤ f t := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hL : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hR : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  rcases le_total 0 t with hp | hn
  · have h := hf.2 h0 hR (sub_nonneg.mpr ht.2) hp (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
    rw [abs_of_nonneg hp]
    linarith [mul_nonneg hp hr]
  · have ha : 0 ≤ 1 + t := by linarith [ht.1]
    have hb : 0 ≤ -t := neg_nonneg.mpr hn
    have h := hf.2 h0 hL ha hb (by ring : (1 + t) + -t = 1)
    simp only [smul_eq_mul, mul_zero, mul_neg, mul_one, neg_neg, zero_add] at h
    rw [abs_of_nonpos hn, sub_neg_eq_add]
    linarith [mul_nonneg hb hl]

lemma slice_reflection_upper {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc (-1 : ℝ) 1) f)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : f t + f (-t) ≤ 2 * f 0 := by
  have hn : -t ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith [ht.1, ht.2]
  have h := hf.2 ht hn (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) + 1/2 = 1)
  simp only [smul_eq_mul] at h
  rw [show (1 / 2 : ℝ) * t + 1 / 2 * -t = 0 by ring] at h
  linarith

#check intervalIntegral.integral_comp_neg
#check IntervalIntegrable.comp_neg
#check intervalIntegral.integral_mono_on
#check intervalIntegral.integral_add
#check intervalIntegral.integral_const_mul
#check intervalIntegral.integral_const
#check intervalIntegral.integral_add_adjacent_intervals
#check intervalIntegral.integral_congr
#check integral_id
```
