```lean
namespace WindowCone

open scoped RealInnerProductSpace
open InnerProductSpace MeasureTheory Filter Set

abbrev X := EuclideanSpace ℝ (Fin 3)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def energy (v w : Ω → X) (z : Ω) : ℝ :=
  ‖v z‖^2 + ‖w z‖^2

noncomputable def axial (a : X) (v w : Ω → X) (z : Ω) : ℝ :=
  ⟪a,v z⟫_ℝ^2 + ⟪a,w z⟫_ℝ^2

theorem transverse_axial_bound (a n w : X) (ha : ‖a‖ = 1) (hn : ‖n‖ = 1)
    (hw : ⟪n,w⟫_ℝ = 0) :
    ⟪a,w⟫_ℝ^2 ≤ (1 - ⟪a,n⟫_ℝ^2) * ‖w‖^2 := by
  let q := a - ⟪a,n⟫_ℝ • n
  have hq : ‖q‖^2 = 1 - ⟪a,n⟫_ℝ^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [q, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm n a, real_inner_self_eq_norm_sq, ha,
      norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hpair : ⟪q,w⟫_ℝ = ⟪a,w⟫_ℝ := by
    simp [q, inner_sub_left, real_inner_smul_left, hw]
  have hle := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm q w) 2
  rwa [hpair, sq_abs, mul_pow, hq] at hle

theorem axial_integrable {v w : Ω → X} (hv : AEStronglyMeasurable v μ)
    (hw : AEStronglyMeasurable w μ) (he : Integrable (energy v w) μ)
    {a : X} (ha : ‖a‖ = 1) : Integrable (axial a v w) μ := by
  apply he.mono'
  · unfold axial
    fun_prop
  · filter_upwards with z
    have H (x : X) : ⟪a,x⟫_ℝ^2 ≤ ‖x‖^2 := by
      simpa only [sq_abs, ha, one_mul] using
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a x) 2
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ axial a v w z by unfold axial; positivity)]
    exact add_le_add (H _) (H _)

theorem energy_of_equal_axial {v w : Ω → X} (hv : AEStronglyMeasurable v μ)
    (hw : AEStronglyMeasurable w μ) (he : Integrable (energy v w) μ) {c : ℝ}
    (hu : ∀ a : X, ‖a‖ = 1 → (∫ z, axial a v w z ∂μ) = c) :
    (∫ z, energy v w z ∂μ) = 3 * c := by
  let b : OrthonormalBasis (Fin 3) ℝ X := EuclideanSpace.basisFun _ _
  have parseval (x : X) : ‖x‖^2 = ∑ i, ⟪b i,x⟫_ℝ^2 := by
    have hcoeff (i : Fin 3) : (b.repr x) i = ⟪b i,x⟫_ℝ := by
      first
      | exact OrthonormalBasis.repr_apply_apply b x i
      | calc
          _ = ⟪b i, ∑ j, (b.repr x) j • b j⟫_ℝ := by
            simp [inner_sum, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
          _ = _ := congrArg (fun y : X => ⟪b i,y⟫_ℝ) (b.sum_repr x)
    calc
      _ = ⟪x,x⟫_ℝ := (real_inner_self_eq_norm_sq x).symm
      _ = ⟪∑ i, (b.repr x) i • b i,x⟫_ℝ :=
        congrArg (fun y : X => ⟪y,x⟫_ℝ) (b.sum_repr x).symm
      _ = _ := by simp only [sum_inner, real_inner_smul_left, hcoeff, pow_two]
  have hb (i : Fin 3) := b.orthonormal.norm_eq_one i
  have hi (i : Fin 3) := axial_integrable hv hw he (hb i)
  have hc (i : Fin 3) := hu (b i) (hb i)
  calc
    _ = ∫ z, ∑ i, axial (b i) v w z ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [energy, axial, Finset.sum_add_distrib, ← parseval]
    _ = ∑ i, ∫ z, axial (b i) v w z ∂μ := by
      first
      | exact integral_finsetSum _ (fun i _ => hi i)
      | exact integral_finset_sum _ (fun i _ => hi i)
      | simp only [Fin.sum_univ_three]
        rw [integral_add ((hi 0).add (hi 1)) (hi 2), integral_add (hi 0) (hi 1)]
    _ = _ := by simp [hc] <;> ring

theorem cone_leakage {v w dir : Ω → X} (hv : AEStronglyMeasurable v μ)
    (hw : AEStronglyMeasurable w μ) (he : Integrable (energy v w) μ)
    (a : X) (ha : ‖a‖ = 1) (κ : ℝ) (outside : Set Ω) (hs : MeasurableSet outside)
    (hn : ∀ᵐ z ∂μ, ‖dir z‖ = 1)
    (hperp : ∀ᵐ z ∂μ, ⟪dir z,v z⟫_ℝ = 0 ∧ ⟪dir z,w z⟫_ℝ = 0)
    (hcone : ∀ᵐ z ∂μ, z ∉ outside → 1 - ⟪a,dir z⟫_ℝ^2 ≤ κ)
    (hbalance : (∫ z, axial a v w z ∂μ) = (∫ z, energy v w z ∂μ) / 3) :
    (1 / 3 - κ) * (∫ z, energy v w z ∂μ) ≤
      (1 - κ) * (∫ z in outside, energy v w z ∂μ) := by
  classical
  have hbound : ∀ᵐ z ∂μ, axial a v w z ≤
      κ * energy v w z + (1-κ) * outside.indicator (energy v w) z := by
    filter_upwards [hn, hperp, hcone] with z hunit horth hc
    have hE : 0 ≤ energy v w z := by unfold energy; positivity
    have hp : axial a v w z ≤ (1 - ⟪a,dir z⟫_ℝ^2) * energy v w z := by
      unfold axial energy
      rw [mul_add]
      exact add_le_add (transverse_axial_bound _ _ _ ha hunit horth.1)
        (transverse_axial_bound _ _ _ ha hunit horth.2)
    by_cases hz : z ∈ outside
    · rw [indicator_of_mem hz]
      calc
        _ ≤ (1 - ⟪a,dir z⟫_ℝ^2) * energy v w z := hp
        _ ≤ 1 * energy v w z :=
          mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _)) hE
        _ = _ := by ring
    · rw [indicator_of_notMem hz, mul_zero, add_zero]
      exact hp.trans (mul_le_mul_of_nonneg_right (hc hz) hE)
  have hval : (∫ z, axial a v w z ∂μ) ≤ κ * (∫ z, energy v w z ∂μ) +
      (1-κ) * (∫ z in outside, energy v w z ∂μ) := calc
    _ ≤ ∫ z, κ * energy v w z + (1-κ) * outside.indicator (energy v w) z ∂μ :=
      integral_mono_ae (axial_integrable hv hw he ha)
        ((he.const_mul κ).add ((he.indicator hs).const_mul (1-κ))) hbound
    _ = _ := by
      rw [integral_add (he.const_mul κ) ((he.indicator hs).const_mul (1-κ)),
        integral_const_mul, integral_const_mul, integral_indicator hs]
  rw [hbalance] at hval
  linarith only [hval]

end WindowCone
```
