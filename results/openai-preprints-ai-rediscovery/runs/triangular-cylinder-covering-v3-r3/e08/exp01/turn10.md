```lean
open Set MeasureTheory intervalIntegral

-- At x=t≥0, the positive saving over the cheaper edge cylinder is at
-- most this quantity if the tilted cores occupy a product of two sets
-- of respective lengths s,w. U,V bound their available strip widths.
lemma mesh_product_slice {t s w U V : ℝ} (hs : s ≤ 1+t) (hw : w ≤ 1-t)
    (hu : s ≤ U) (hv : w ≤ V) (hV : 0 ≤ V) :
    max (s+w-(1+t)) 0 ≤ min V (max (U-2*t) 0) := by
  apply le_min
  · exact max_le (by linarith) hV
  · exact max_le_max (by linarith) le_rfl

private lemma mesh_ramp_integral (u : ℝ) (hu : u ≤ 2) :
    (∫ x : ℝ in 0..1, max (u-2*x) 0) = (max u 0)^2/4 := by
  by_cases h : 0 ≤ u
  · have h₀ : (0 : ℝ) ≤ u/2 := by linarith
    have h₁ : u/2 ≤ 1 := by linarith
    have hc : Continuous (fun x : ℝ => max (u-2*x) 0) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (0 : ℝ) (u/2)) (hc.intervalIntegrable (u/2) 1)]
    have firstPart : (∫ x : ℝ in 0..u/2, max (u-2*x) 0) =
        ∫ x : ℝ in 0..u/2, u-2*x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le h₀] at hx
      exact max_eq_left (by linarith [hx.2])
    have lastPart : (∫ x : ℝ in u/2..1, max (u-2*x) 0) =
        ∫ _x : ℝ in u/2..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le h₁] at hx
      exact max_eq_right (by linarith [hx.1])
    rw [firstPart,lastPart,intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => 2*x) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_id, max_eq_left h]
    simp only [intervalIntegral.integral_const,smul_eq_mul]
    ring
  · have hz : (∫ x : ℝ in 0..1, max (u-2*x) 0) =
        ∫ _x : ℝ in 0..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
      exact max_eq_right (by linarith [hx.1])
    simp [hz,max_eq_right (le_of_not_ge h)]

private lemma mesh_min_ramps (u v t : ℝ) (hv : 0 ≤ v) :
    min v (max (u-2*t) 0) = max (u-2*t) 0 - max ((u-v)-2*t) 0 := by
  simp only [max_def,min_def]
  split_ifs <;> linarith

-- Hence the TOTAL edge saving on BOTH sides of the seam is ≤ UV/2.
-- The cap U,V≤2 loses nothing: every physical slice width is ≤2.
lemma mesh_product_repair_integral {U V : ℝ} (hu : U ∈ Icc (0:ℝ) 2)
    (hv : V ∈ Icc (0:ℝ) 2) :
    (∫ t : ℝ in 0..1, min V (max (U-2*t) 0) + min U (max (V-2*t) 0)) =
      U*V/2 := by
  have hc (z : ℝ) : IntervalIntegrable (fun x : ℝ => max (z-2*x) 0) volume 0 1 :=
    (show Continuous (fun x : ℝ => max (z-2*x) 0) by fun_prop).intervalIntegrable _ _
  simp_rw [mesh_min_ramps U V _ hv.1,mesh_min_ramps V U _ hu.1]
  rw [intervalIntegral.integral_add ((hc U).sub (hc (U-V))) ((hc V).sub (hc (V-U))),
      intervalIntegral.integral_sub (hc U) (hc (U-V)),
      intervalIntegral.integral_sub (hc V) (hc (V-U)),
      mesh_ramp_integral U hu.2, mesh_ramp_integral V hv.2,
      mesh_ramp_integral (U-V) (by linarith [hu.2,hv.1]),
      mesh_ramp_integral (V-U) (by linarith [hv.2,hu.1]),
      max_eq_left hu.1,max_eq_left hv.1]
  by_cases h : U ≤ V
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h)),
        max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
    ring
```
