```lean
theorem corner_pair_majority (u v : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    min (u+v) (2-u-v) ≤ 2*(u*(1-v)+v*(1-u)) := by
  by_cases h : u+v ≤ 1
  · apply (min_le_left _ _).trans
    nlinarith only [sq_nonneg (u-v),
      mul_nonneg (add_nonneg hu hv) (sub_nonneg.mpr h)]
  · apply (min_le_right _ _).trans
    nlinarith only [sq_nonneg (u-v),
      mul_nonneg (add_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hv'))
        (sub_nonneg.mpr (le_of_not_ge h))]

theorem corner_global_matching_concentration (p q r a b : ℝ)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hpq : q ≤ p) (hpr : r ≤ p)
    (hs : p+q+r = 1+a-b)
    (hcoll : (2/3 : ℝ)*p*(q+r) ≤ a)
    (ha : 0 ≤ a) (ha' : a ≤ 1/24) (hb : b ≤ 1/8) :
    3/4 ≤ p ∧ (1-p)+q+r ≤ 3*a+b := by
  have hp₀ : 7/24 ≤ p := by linarith
  have hl₀ := mul_nonneg (sub_nonneg.mpr hp₀) (add_nonneg hq hr)
  have hp₁ : 1/2 ≤ p := by linarith
  have hl₁ := mul_nonneg (sub_nonneg.mpr hp₁) (add_nonneg hq hr)
  have hp₂ : 3/4 ≤ p := by linarith
  have hl₂ := mul_nonneg (sub_nonneg.mpr hp₂) (add_nonneg hq hr)
  exact ⟨hp₂, by linarith⟩
```
