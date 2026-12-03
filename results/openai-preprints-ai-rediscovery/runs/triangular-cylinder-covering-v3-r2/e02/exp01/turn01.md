```lean
theorem slice_secant_minorant {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) (hab : a < b) (hx : x ∈ Icc a b) :
    ((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b ≤ f x := by
  have hd : 0 < b - a := sub_pos.mpr hab
  have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    field_simp
    <;> ring
  have harg : ((b - x) / (b - a)) * a + ((x - a) / (b - a)) * b = x := by
    field_simp
    <;> ring
  have h := hf.2 (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
    (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩)
    (div_nonneg (sub_nonneg.mpr hx.2) hd.le)
    (div_nonneg (sub_nonneg.mpr hx.1) hd.le) hsum
  simpa only [smul_eq_mul, harg] using h

theorem slice_reflection_majorant {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) (hx : x ∈ Icc a b) :
    f x + f (a + b - x) ≤ 2 * f ((a + b) / 2) := by
  have hy : a + b - x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := hf.2 hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul, show (1 / 2 : ℝ) * x + 1 / 2 * (a + b - x) = (a + b) / 2 by ring] at h
  linarith

#check intervalIntegral.integral_comp_sub_left
#check IntervalIntegrable.comp_sub_left
#check intervalIntegral.integral_add
#check intervalIntegral.integral_const
#check intervalIntegral.integral_mono_on
#check intervalIntegral.integral_add_adjacent_intervals
#check IntervalIntegrable.mono_set
#check intervalIntegral.integral_id
#check intervalIntegral.integral_const_mul
#check intervalIntegral.integral_comp_add_right
#check IntervalIntegrable.comp_add_right
#check ConcaveOn.subset
#check ConcaveOn.intervalIntegrable
```
