import Mathlib

namespace Problem

open ContDiff Set MeasureTheory

noncomputable
def divR (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (fderiv ℝ v x).trace ℝ (EuclideanSpace ℝ (Fin 3))

structure AdmissibleInit (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  cinf : ContDiff ℝ ∞ u₀
  solenoidal : ∀ x, divR u₀ x = 0
  rapid_decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖) ^ K

structure EulerGlobalSol
    (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop where
  equation : ∀ x, ∀ t ≥ 0,
    derivWithin (v x ·) (Set.Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      -gradient (p · t) x
  incompressible : ∀ x, ∀ t ≥ 0, divR (v · t) x = 0
  init : ∀ x, v x 0 = u₀ x
  v_smooth : ContDiffOn ℝ ∞ (↿v) (Set.univ ×ˢ Set.Ici 0)
  p_smooth : ContDiffOn ℝ ∞ (↿p) (Set.univ ×ˢ Set.Ici 0)
  square_integrable : ∀ t ≥ 0, MemLp (‖v · t‖) 2
  bounded_energy : ∃ E : ℝ, ∀ t ≥ 0, (∫ x : EuclideanSpace ℝ (Fin 3), ‖v x t‖ ^ 2) < E

def P : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
    AdmissibleInit u₀ → ∃ v p, EulerGlobalSol u₀ v p

-- library carried over from euler-v3-r1

-- from e01/library/l00
theorem AdmissibleInit.deriv_memLp_two
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) (m : ℕ) :
    MemLp (iteratedFDeriv ℝ m u₀) 2 := by
  have hm : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hf := ContDiff.continuous_iteratedFDeriv hm h.cinf
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
  obtain ⟨C, hC⟩ := h.rapid_decay m 2
  have hw : Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
      (1 + ‖x‖) ^ (-(4 : ℝ))) :=
    integrable_one_add_norm (by norm_num [finrank_euclideanSpace])
  apply (hw.const_mul (C ^ 2)).mono' (hf.norm.pow 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  have h₂ : (1 + ‖x‖) ^ (2 : ℝ) = (1 + ‖x‖) ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (1 + ‖x‖) 2
  have h₄ : (1 + ‖x‖) ^ (4 : ℝ) = (1 + ‖x‖) ^ (4 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (1 + ‖x‖) 4
  have hb := hC x
  rw [h₂] at hb
  change ‖‖iteratedFDeriv ℝ m u₀ x‖ ^ 2‖ ≤ C ^ 2 * (1 + ‖x‖) ^ (-(4 : ℝ))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.rpow_neg (by positivity), h₄]
  calc
    ‖iteratedFDeriv ℝ m u₀ x‖ ^ 2 ≤ (C / (1 + ‖x‖) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = _ := by rw [div_pow, ← pow_mul, div_eq_mul_inv]

-- from e01/library/l01
theorem AdmissibleInit.deriv_norm_memLp_two
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) (m : ℕ) :
    MemLp (fun x => ‖iteratedFDeriv ℝ m u₀ x‖) 2 :=
  (h.deriv_memLp_two m).norm

-- from e01/library/l02
theorem AdmissibleInit.velocity_norm_memLp_two
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) : MemLp (fun x => ‖u₀ x‖) 2 := by
  simpa only [norm_iteratedFDeriv_zero] using h.deriv_norm_memLp_two 0

-- from e01/library/l03
theorem AdmissibleInit.energy_integrable
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) : Integrable (fun x => ‖u₀ x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq h.cinf.continuous.norm.aestronglyMeasurable).1
    h.velocity_norm_memLp_two

section

open Set Filter MeasureTheory Metric
open scoped Topology

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem divR_timeIntegratedFlux
    {J : E₃ → ℝ → E₃} {T : ℝ} (hT : 0 ≤ T)
    (hJ : ContinuousOn (Function.uncurry J) (univ ×ˢ Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun y => J y t))
    (hD : ContinuousOn
      (fun z : E₃ × ℝ => fderiv ℝ (fun y => J y z.2) z.1)
      (univ ×ˢ Icc 0 T)) (x : E₃) :
    divR (fun y => ∫ t in (0 : ℝ)..T, J y t) x =
      ∫ t in (0 : ℝ)..T, divR (fun y => J y t) x := by
  letI : CompleteSpace (E₃ →L[ℝ] E₃) := inferInstance
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
  let D : E₃ → ℝ → (E₃ →L[ℝ] E₃) :=
    fun y t => fderiv ℝ (fun z => J z t) y
  have hDc : ContinuousOn (fun z : E₃ × ℝ => D z.1 z.2)
      (univ ×ˢ Icc 0 T) := hD
  have slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [CompleteSpace F] {f : E₃ × ℝ → F}
      (hf : ContinuousOn f (univ ×ˢ Icc 0 T)) (y : E₃) :
      Integrable (fun t => f (y, t)) μ := by
    have hi : IntervalIntegrable (fun t => f (y, t)) volume 0 T := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hT]
      have hg : Continuous (fun t : ℝ => (y, t)) := by fun_prop
      exact hf.comp hg.continuousOn (fun t ht => ⟨mem_univ _, ht⟩)
    exact hi.1
  have hJi (y : E₃) : Integrable (J y) μ := slice hJ y
  have hDi (y : E₃) : Integrable (D y) μ := slice hDc y
  have hk : IsCompact (closedBall x 1 ×ˢ Icc (0 : ℝ) T) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn
    (hDc.mono (by intro z hz; exact ⟨mem_univ _, hz.2⟩))
  have hci : Integrable (fun _ : ℝ => C) μ :=
    slice (f := fun _ => C) continuousOn_const x
  have htμ : ∀ᵐ t ∂μ, t ∈ Ioc (0 : ℝ) T :=
    ae_restrict_mem measurableSet_Ioc
  have hb : ∀ᵐ t ∂μ, ∀ y ∈ ball x 1, ‖D y t‖ ≤ C := by
    filter_upwards [htμ] with t ht
    intro y hy
    exact hC (y, t) ⟨ball_subset_closedBall hy, ht.1.le, ht.2⟩
  have hdμ : ∀ᵐ t ∂μ, ∀ y ∈ ball x 1,
      HasFDerivAt (fun z => J z t) (D y t) y := by
    filter_upwards [htμ] with t ht
    intro y _
    exact ((hd t ⟨ht.1.le, ht.2⟩) y).hasFDerivAt
  have hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (J y) μ :=
    Eventually.of_forall fun y => (hJi y).aestronglyMeasurable
  have hnh : ball x (1 : ℝ) ∈ 𝓝 x := ball_mem_nhds x one_pos
  have hF : HasFDerivAt (fun y => ∫ t, J y t ∂μ)
      (∫ t, D x t ∂μ) x := by
    first
    | exact (hasFDerivAt_integral_of_dominated_of_fderiv_le
        (by norm_num : (0 : ℝ) < 1) hm (hJi x) (hDi x).aestronglyMeasurable
        hb hci hdμ).2
    | exact (hasFDerivAt_integral_of_dominated_of_fderiv_le
        hnh hm (hJi x) (hDi x).aestronglyMeasurable hb hci hdμ).2
  let trL : (E₃ →L[ℝ] E₃) →ₗ[ℝ] ℝ :=
    { toFun := fun A => LinearMap.trace ℝ E₃ A.toLinearMap
      map_add' := fun A B => (LinearMap.trace ℝ E₃).map_add A.toLinearMap B.toLinearMap
      map_smul' := fun c A => (LinearMap.trace ℝ E₃).map_smul c A.toLinearMap }
  let tr : (E₃ →L[ℝ] E₃) →L[ℝ] ℝ := trL.toContinuousLinearMap
  simp only [intervalIntegral.integral_of_le hT]
  change tr (fderiv ℝ (fun y => ∫ t, J y t ∂μ) x) = ∫ t, tr (D x t) ∂μ
  rw [hF.fderiv]
  first
  | exact tr.integral_comp_comm (hDi x)
  | exact (tr.integral_comp_comm (hDi x)).symm

end



end Problem
