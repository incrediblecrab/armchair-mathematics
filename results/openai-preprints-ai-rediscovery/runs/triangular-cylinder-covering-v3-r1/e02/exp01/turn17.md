```lean
-- Normalize the diameter of the small benchmark tetrahedron to 1.
-- Its three apex edges then have lengths 3/4, sqrt(13)/4, sqrt(13)/4.
-- If the apex is a height extremum, orient it to height 1. Either
-- the triangle at height l or an inscribed parallelogram certifies
-- the cost attained by the opposite-edge slicing.
theorem cut_benchmark_cap_peak {k l p q : ℝ} (hk : 0 ≤ k) (hl : l ≤ 1)
    (hp : p ≤ 1)
    (hq : q^2 ≤ (1-l) + l*(13/16) - l*(1-l)*(9/16)) :
    (l < 1 ∧ 1-k ≤ (1+Real.sqrt 13/4)*(1-l)) ∨
    p+q ≤ 1+Real.sqrt 13/4 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
  have hn := Real.sqrt_nonneg 13
  by_cases h : l ≤ 1/3
  · left
    have hh : 2 ≤ Real.sqrt 13 := by nlinarith only [hs, hn, sq_nonneg (Real.sqrt 13-2)]
    refine ⟨by linarith, ?_⟩
    nlinarith only [hk, h, hh,
      mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hl)]
  · right
    have hsq : q^2 ≤ (Real.sqrt 13/4)^2 := by
      nlinarith only [hs, hq,
        mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hl)]
    have hle : q ≤ Real.sqrt 13/4 := by
      by_contra! hh
      nlinarith only [hsq, mul_pos (sub_pos.mpr hh)
        (show 0 < q+Real.sqrt 13/4 by linarith only [hn, hh])]
    linarith only [hle,hp]

theorem cut_benchmark_exact_ratio :
    (1/144 : ℝ) / (2*(Real.sqrt 2/6+Real.sqrt 26/24)*Real.sqrt 2) =
      (4-Real.sqrt 13)/72 := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h13 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
  have h26 : Real.sqrt 26 = Real.sqrt 2 * Real.sqrt 13 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [h26, div_eq_iff (by positivity)]
  linear_combination ((4-Real.sqrt 13)*(4+Real.sqrt 13)/864)*(-h2) + h13/432

-- Trapezoid bound for concave slice widths (including tied vertex heights).
theorem cut_slice_trapezoid {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ConcaveOn ℝ (Icc a b) f) (hc : ContinuousOn f (Icc a b)) :
    (b-a)*(f a+f b)/2 ≤ ∫ t in a..b, f t := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  let L := fun t : ℝ => ((b-t)*f a + (t-a)*f b)/(b-a)
  have hcont : Continuous L := by dsimp [L]; fun_prop
  have hle (t : ℝ) (ht : t ∈ Icc a b) : L t ≤ f t := by
    let x := (b-t)/(b-a)
    let y := (t-a)/(b-a)
    have hd := sub_pos.mpr hab'
    have hxy : x+y=1 := by dsimp [x,y]; field_simp; ring
    have h := hf.2 (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
      (show b ∈ Icc a b from ⟨hab,le_rfl⟩)
      (div_nonneg (sub_nonneg.mpr ht.2) hd.le : 0 ≤ x)
      (div_nonneg (sub_nonneg.mpr ht.1) hd.le : 0 ≤ y) hxy
    simp only [smul_eq_mul] at h
    have he : x*a+y*b=t := by dsimp [x,y]; field_simp; ring
    rw [he] at h
    convert h using 1 <;> dsimp [L,x,y] <;> ring
  have hmono := intervalIntegral.integral_mono_on hab
    (hcont.intervalIntegrable (μ := volume) a b)
    (hc.intervalIntegrable_of_Icc hab) hle
  have hg : L = fun t => (b*f a-a*f b)/(b-a) + ((f b-f a)/(b-a))*t := by
    funext t; dsimp [L]; ring
  rw [hg, intervalIntegral.integral_add (intervalIntegrable_const)
    ((continuous_const.mul continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_id, smul_eq_mul] at hmono
  convert hmono using 1 <;> field_simp <;> ring
```
