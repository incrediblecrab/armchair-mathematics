```lean
namespace BipyramidOverlap

noncomputable def tent (h k c R t : ℝ) : ℝ :=
  max (min (R - (t-c)/h) (R + (t-c)/k)) 0

private theorem affine_sq_integral (a b m d : ℝ) :
    (∫ t in a..b, (m*t+d)^2) =
      (m^2*b^3/3 + m*d*b^2 + d^2*b) - (m^2*a^3/3 + m*d*a^2 + d^2*a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    convert (((((hasDerivAt_id x).pow 3).const_mul (m^2)).div_const 3).add
      (((hasDerivAt_id x).pow 2).const_mul (m*d))).add
      ((hasDerivAt_id x).const_mul (d^2)) using 1 <;>
      (try funext y) <;> dsimp <;> ring
  · exact (by fun_prop : Continuous (fun t : ℝ => (m*t+d)^2)).intervalIntegrable _ _

theorem integral_tent_sq (h k c R : ℝ) (hh : 0 < h) (hk : 0 < k) (hR : 0 ≤ R) :
    (∫ t : ℝ, (tent h k c R t)^2) = (h+k)*R^3/3 := by
  let L := c-k*R
  let U := c+h*R
  let f := fun t : ℝ => ((1/k)*t+(R-c/k))^2
  let g := fun t : ℝ => ((-1/h)*t+(R+c/h))^2
  have hL : L ≤ c := by dsimp [L]; linarith [mul_nonneg hk.le hR]
  have hU : c ≤ U := by dsimp [U]; linarith [mul_nonneg hh.le hR]
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have eq : (fun t => (tent h k c R t)^2) =
      fun t => (Ioc L c).indicator f t + (Ioc c U).indicator g t := by
    funext t
    by_cases ht : t ≤ c
    · have h₁ : (t-c)/h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hh.le
      have h₂ : (t-c)/k ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hk.le
      have he : R + (t-c)/k ≤ R - (t-c)/h := by linarith only [h₁,h₂]
      have hout : t ∉ Ioc c U := fun ht' => (not_lt_of_ge ht) ht'.1
      rw [indicator_of_notMem hout, add_zero, tent, min_eq_right he]
      by_cases hl : L < t
      · have hp : -R ≤ (t-c)/k := (le_div_iff₀ hk).2 (by dsimp [L] at hl; linarith)
        rw [max_eq_left (by linarith), indicator_of_mem (show t ∈ Ioc L c from ⟨hl,ht⟩)]
        dsimp [f]; ring
      · have hp : (t-c)/k ≤ -R := (div_le_iff₀ hk).2 (by dsimp [L] at hl; linarith)
        rw [max_eq_right (by linarith), indicator_of_notMem (fun ht' : t ∈ Ioc L c => hl ht'.1)]
        norm_num
    · have ht' : c < t := lt_of_not_ge ht
      have h₁ : 0 ≤ (t-c)/h := div_nonneg (sub_nonneg.mpr ht'.le) hh.le
      have h₂ : 0 ≤ (t-c)/k := div_nonneg (sub_nonneg.mpr ht'.le) hk.le
      have he : R - (t-c)/h ≤ R + (t-c)/k := by linarith only [h₁,h₂]
      rw [indicator_of_notMem (fun h' : t ∈ Ioc L c => ht h'.2), zero_add,
        tent, min_eq_left he]
      by_cases hu : t ≤ U
      · have hp : (t-c)/h ≤ R := (div_le_iff₀ hh).2 (by dsimp [U] at hu; linarith)
        rw [max_eq_left (by linarith), indicator_of_mem (show t ∈ Ioc c U from ⟨ht',hu⟩)]
        dsimp [g]; ring
      · have hp : R ≤ (t-c)/h := (le_div_iff₀ hh).2 (by dsimp [U] at hu; linarith)
        rw [max_eq_right (by linarith), indicator_of_notMem (fun h' : t ∈ Ioc c U => hu h'.2)]
        norm_num
  have hfi : IntegrableOn f (Icc L c) volume :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  have hgi : IntegrableOn g (Icc c U) volume :=
    hg.continuousOn.integrableOn_compact isCompact_Icc
  have hi : Integrable ((Ioc L c).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hfi.mono_set Ioc_subset_Icc_self)
  have hj : Integrable ((Ioc c U).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hgi.mono_set Ioc_subset_Icc_self)
  calc
    (∫ t : ℝ, (tent h k c R t)^2) =
        ∫ t : ℝ, (Ioc L c).indicator f t + (Ioc c U).indicator g t := congrArg _ eq
    _ = (∫ t in L..c, f t) + ∫ t in c..U, g t := by
      rw [integral_add hi hj, integral_indicator measurableSet_Ioc,
        integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hL,
        intervalIntegral.integral_of_le hU]
    _ = _ := by
      dsimp only [f,g]
      rw [affine_sq_integral, affine_sq_integral]
      dsimp only [L,U]
      field_simp [hk.ne', hh.ne'] <;> ring

end BipyramidOverlap
```
