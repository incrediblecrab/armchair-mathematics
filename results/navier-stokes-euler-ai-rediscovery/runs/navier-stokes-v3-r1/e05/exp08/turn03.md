```lean
namespace WindowStress

open scoped RealInnerProductSpace
open InnerProductSpace MeasureTheory Filter Set

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem scalar_of_linear_projection (S L : X →ₗ[ℝ] X) (hs : S.IsSymmetric)
    (h : ∀ n : X, ‖n‖ = 1 → L n = S n - ⟪S n, n⟫_ℝ • n) :
    S = (LinearMap.trace ℝ X S / 3) • LinearMap.id := by
  have hd : Module.finrank ℝ X = 3 := by norm_num [X]
  let b := hs.eigenvectorBasis hd
  have hev (j : Fin 3) : S (b j) = hs.eigenvalues hd j • b j :=
    hs.apply_eigenvectorBasis hd j
  have hb (j : Fin 3) : ‖b j‖ = 1 := b.orthonormal.norm_eq_one j
  have hL : L = 0 := by
    apply b.toBasis.ext
    intro j
    change L (b j) = 0
    rw [h _ (hb j), hev, real_inner_smul_left, real_inner_self_eq_norm_sq, hb]
    simp
  have line (x : X) : ∃ c : ℝ, S x = c • x := by
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    let n := ‖x‖⁻¹ • x
    have hn : ‖n‖ = 1 := by simp [n, norm_smul, hr]
    have hxn : ‖x‖ • n = x := by simp [n, smul_smul, hr]
    have hp := h n hn
    rw [hL] at hp
    have hSn : S n = ⟪S n, n⟫_ℝ • n := sub_eq_zero.mp hp.symm
    refine ⟨⟪S n, n⟫_ℝ, ?_⟩
    calc
      S x = S (‖x‖ • n) := congrArg S hxn.symm
      _ = ‖x‖ • S n := map_smul S _ _
      _ = ‖x‖ • (⟪S n, n⟫_ℝ • n) := congrArg (fun z : X => ‖x‖ • z) hSn
      _ = _ := by rw [smul_comm ‖x‖, hxn]
  let u : X := ∑ j, b j
  obtain ⟨c, hc⟩ := line u
  have hu (j : Fin 3) : ⟪u, b j⟫_ℝ = 1 := by
    simp [u, sum_inner, orthonormal_iff_ite.mp b.orthonormal]
  have hec (j : Fin 3) : c = hs.eigenvalues hd j := by
    have eq := hs u (b j)
    simpa only [hc, hev, real_inner_smul_left, real_inner_smul_right, hu, mul_one] using eq
  have hSc : S = c • LinearMap.id := by
    apply b.toBasis.ext
    intro j
    change S (b j) = c • b j
    rw [hev, ← hec]
  have ht : LinearMap.trace ℝ X S = c * 3 := by simp [hSc, LinearMap.trace_id, hd]
  rw [ht, show c * 3 / 3 = c by ring]
  exact hSc

theorem transverse_axial_bound (a n w : X) (ha : ‖a‖ = 1) (hn : ‖n‖ = 1)
    (hw : ⟪n, w⟫_ℝ = 0) :
    ⟪a, w⟫_ℝ ^ 2 ≤ (1 - ⟪a, n⟫_ℝ ^ 2) * ‖w‖ ^ 2 := by
  let q := a - ⟪a, n⟫_ℝ • n
  have hq : ‖q‖ ^ 2 = 1 - ⟪a, n⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [q, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm n a, real_inner_self_eq_norm_sq, ha,
      norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hpair : ⟪q, w⟫_ℝ = ⟪a, w⟫_ℝ := by
    simp [q, inner_sub_left, real_inner_smul_left, hw]
  have hle := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm q w) 2
  rwa [hpair, sq_abs, mul_pow, hq] at hle

#check tendsto_integral_filter_of_dominated_convergence
#check tendsto_integral_of_dominated_convergence
#check Real.continuous_sinc
#check Real.sinc_zero
#check Real.sinc_of_ne_zero
#check Real.abs_sinc_le_one
#check Real.norm_sin_le
#check Real.abs_sin_le_abs
#check Integrable.bdd_mul
#check Integrable.mono'
#check AEStronglyMeasurable.smul
#check MeasureTheory.integral_smul
#check MeasureTheory.integral_add
#check MeasureTheory.integral_inner
#check ContinuousLinearMap.integral_comp_comm
#check tendsto_nhds_unique
#check Filter.Tendsto.congr'
#check Filter.Tendsto.smul
#check tendsto_id
#check continuousAt_id
#check MeasureTheory.eLpNorm_mono_ae

end WindowStress
```
