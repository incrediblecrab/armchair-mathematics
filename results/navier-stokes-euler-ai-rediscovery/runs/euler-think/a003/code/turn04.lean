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

open scoped Interval Topology
open Filter

theorem divR_timeIntegratedFlux
    {J : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {T : ℝ} (hT : 0 ≤ T)
    (hJ : ContinuousOn (↿J) (univ ×ˢ Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, Differentiable ℝ (J · t))
    (hA : ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => fderiv ℝ (J · z.2) z.1)
      (univ ×ˢ Icc 0 T))
    (x : EuclideanSpace ℝ (Fin 3)) :
    divR (fun y => ∫ t in (0 : ℝ)..T, J y t) x =
      ∫ t in (0 : ℝ)..T, divR (J · t) x := by
  let X := EuclideanSpace ℝ (Fin 3)
  let A (y : X) (t : ℝ) : X →L[ℝ] X := fderiv ℝ (J · t) y
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  change ContinuousOn (Function.uncurry A) (univ ×ˢ Icc 0 T) at hA
  have slice {Y : Type} [NormedAddCommGroup Y] (f : X → ℝ → Y)
      (hf : ContinuousOn (Function.uncurry f) (univ ×ˢ Icc 0 T)) (y : X) :
      Integrable (f y) μ := by
    have hm : ContinuousOn (fun t : ℝ => (y, t)) (Icc 0 T) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hs : MapsTo (fun t : ℝ => (y, t)) (Icc 0 T) (univ ×ˢ Icc 0 T) :=
      fun _ ht => ⟨mem_univ _, ht⟩
    have hc : ContinuousOn (f y) (Icc 0 T) := hf.comp hm hs
    have hi : IntervalIntegrable (f y) volume 0 T := by
      apply ContinuousOn.intervalIntegrable
      simpa only [uIcc_of_le hT] using hc
    exact hi.1
  have hJi : ∀ y : X, Integrable (J y) μ := slice J hJ
  have hAi : ∀ y : X, Integrable (A y) μ := slice A hA
  have hk : IsCompact (Metric.closedBall x 1 ×ˢ Icc (0 : ℝ) T) :=
    (isCompact_closedBall x 1).prod isCompact_Icc
  have hc : ContinuousOn (Function.uncurry A) (Metric.closedBall x 1 ×ˢ Icc 0 T) :=
    hA.mono fun _ hz => ⟨mem_univ _, hz.2⟩
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hc
  have hae : ∀ᵐ t ∂μ, t ∈ Icc 0 T := by
    have hi : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Ioc 0 T :=
      ae_restrict_mem measurableSet_Ioc
    exact hi.mono fun _ ht => ⟨ht.1.le, ht.2⟩
  have hb : ∀ᵐ t ∂μ, ∀ y ∈ Metric.ball x 1, ‖A y t‖ ≤ C := by
    filter_upwards [hae] with t ht
    intro y hy
    exact hC (y, t) ⟨Metric.ball_subset_closedBall hy, ht⟩
  have hdiff : ∀ᵐ t ∂μ, ∀ y ∈ Metric.ball x 1,
      HasFDerivAt (fun z => J z t) (A y t) y :=
    hae.mono fun t ht y _ => ((hd t ht) y).hasFDerivAt
  have hCi : Integrable (fun _ : ℝ => C) μ :=
    slice (fun _ _ => C) continuousOn_const x
  have hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (J y) μ :=
    Eventually.of_forall fun y => (hJi y).aestronglyMeasurable
  have hs : Metric.ball x 1 ∈ 𝓝 x := Metric.ball_mem_nhds x zero_lt_one
  have hD : HasFDerivAt (fun y => ∫ t, J y t ∂μ) (∫ t, A x t ∂μ) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (𝕜 := ℝ) (F := J) (F' := A) (bound := fun _ => C)
      hs hm (hJi x) (hAi x).aestronglyMeasurable hb hCi hdiff
  let trₗ : (X →L[ℝ] X) →ₗ[ℝ] ℝ :=
    { toFun := fun B => LinearMap.trace ℝ X B.toLinearMap
      map_add' := by
        intro B D
        change LinearMap.trace ℝ X (B.toLinearMap + D.toLinearMap) =
          LinearMap.trace ℝ X B.toLinearMap + LinearMap.trace ℝ X D.toLinearMap
        exact map_add _ _ _
      map_smul' := by
        intro c B
        change LinearMap.trace ℝ X (c • B.toLinearMap) =
          c • LinearMap.trace ℝ X B.toLinearMap
        exact map_smul _ _ _ }
  let tr : (X →L[ℝ] X) →L[ℝ] ℝ := ⟨trₗ, trₗ.continuous_of_finiteDimensional⟩
  simp only [divR, intervalIntegral.integral_of_le hT]
  change tr (fderiv ℝ (fun y => ∫ t, J y t ∂μ) x) = ∫ t, tr (A x t) ∂μ
  rw [hD.fderiv]
  exact (tr.integral_comp_comm (hAi x)).symm



end Problem
