```lean
theorem slice_profile_reflect {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) (hab : a < b) (hx : x ∈ Icc a b) :
    f a + f b ≤ f x + f (a + b - x) ∧
      f x + f (a + b - x) ≤ 2 * f ((a + b) / 2) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hd : 0 < b - a := sub_pos.mpr hab
  let p := (x - a) / (b - a)
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hx.1) hd.le
  have hp' : p ≤ 1 := (div_le_one hd).2 (by linarith [hx.2])
  have he : p * (b - a) = x - a := div_mul_cancel₀ _ hd.ne'
  have h₁ := hf.2 ha hb (sub_nonneg.mpr hp') hp (show 1 - p + p = 1 by ring)
  have h₂ := hf.2 hb ha (sub_nonneg.mpr hp') hp (show 1 - p + p = 1 by ring)
  have hx₁ : (1 - p) * a + p * b = x := by linarith only [he]
  have hx₂ : (1 - p) * b + p * a = a + b - x := by linarith only [he]
  simp only [smul_eq_mul, hx₁, hx₂] at h₁ h₂
  refine ⟨by linarith only [h₁, h₂], ?_⟩
  have hy : a + b - x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := hf.2 hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul,
    show (1 / 2 : ℝ) * x + 1 / 2 * (a + b - x) = (a + b) / 2 by ring] at h
  linarith only [h]

theorem slice_profile_integral_bounds {f : ℝ → ℝ} {a b : ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) (hab : a < b)
    (hi : IntervalIntegrable f volume a b) :
    (b - a) * (f a + f b) ≤ 2 * (∫ x in a..b, f x) ∧
      (∫ x in a..b, f x) ≤ (b - a) * f ((a + b) / 2) := by
  have ea : a + b - a = b := by ring
  have eb : a + b - b = a := by ring
  have hr : IntervalIntegrable (fun x => f (a + b - x)) volume a b := by
    simpa only [ea, eb] using (hi.comp_sub_left (a + b)).symm
  have he : (∫ x in a..b, f x + f (a + b - x)) = 2 * (∫ x in a..b, f x) := by
    rw [intervalIntegral.integral_add hi hr,
      intervalIntegral.integral_comp_sub_left f (a + b), eb, ea]
    ring
  have hlo := intervalIntegral.integral_mono_on hab.le
    (continuous_const.intervalIntegrable a b) (hi.add hr)
    (fun x hx => (slice_profile_reflect hf hab hx).1)
  have hup := intervalIntegral.integral_mono_on hab.le (hi.add hr)
    (continuous_const.intervalIntegrable a b)
    (fun x hx => (slice_profile_reflect hf hab hx).2)
  simp only [intervalIntegral.integral_const, smul_eq_mul, he] at hlo hup
  exact ⟨hlo, by linarith only [hup]⟩

theorem slice_profile_tent_integral {f : ℝ → ℝ} {a b t : ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) (hat : a < t) (htb : t < b)
    (ha : 0 ≤ f a) (hb : 0 ≤ f b) (hi : IntervalIntegrable f volume a b) :
    (b - a) * f t ≤ 2 * (∫ x in a..b, f x) := by
  have hab := hat.trans htb
  have sl : Icc a t ⊆ Icc a b := fun _ hx => ⟨hx.1, hx.2.trans htb.le⟩
  have sr : Icc t b ⊆ Icc a b := fun _ hx => ⟨hat.le.trans hx.1, hx.2⟩
  have il : IntervalIntegrable f volume a t :=
    hi.mono_set (by simpa only [uIcc_of_le hat.le, uIcc_of_le hab.le] using sl)
  have ir : IntervalIntegrable f volume t b :=
    hi.mono_set (by simpa only [uIcc_of_le htb.le, uIcc_of_le hab.le] using sr)
  have hl := (slice_profile_integral_bounds (hf.subset sl (convex_Icc a t)) hat il).1
  have hr := (slice_profile_integral_bounds (hf.subset sr (convex_Icc t b)) htb ir).1
  have he := intervalIntegral.integral_add_adjacent_intervals il ir
  nlinarith only [hl, hr, he, mul_nonneg (sub_nonneg.mpr hat.le) ha,
    mul_nonneg (sub_nonneg.mpr htb.le) hb]
```
