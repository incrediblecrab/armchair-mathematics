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

open scoped RealInnerProductSpace
open InnerProductSpace

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 800000 in
theorem euler_local_energy_balance
    {v : V₃ → ℝ → V₃} {p : V₃ → ℝ → ℝ} {x : V₃} {t : ℝ}
    (ht : 0 ≤ t)
    (hvt : DifferentiableWithinAt ℝ (v x ·) (Ici 0) t)
    (hvx : DifferentiableAt ℝ (v · t) x)
    (hpx : DifferentiableAt ℝ (p · t) x)
    (heq : derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      -gradient (p · t) x)
    (hdiv : divR (v · t) x = 0) :
    derivWithin (fun s => ‖v x s‖ ^ 2) (Ici 0) t +
      divR (fun y => (‖v y t‖ ^ 2 + 2 * p y t) • v y t) x = 0 := by
  classical
  have hrank (l : V₃ →L[ℝ] ℝ) (w : V₃) :
      (l.smulRight w).trace ℝ V₃ = l w := by
    change LinearMap.trace ℝ V₃ (l.toLinearMap.smulRight w) = l w
    first
    | exact LinearMap.trace_smulRight _ _
    | solve | simp
    | let b := Module.finBasis ℝ V₃
      calc
        _ = ∑ i, (b.repr w i) * l (b i) := by
          rw [LinearMap.trace_eq_matrix_trace _ b]
          simp [Matrix.trace, LinearMap.toMatrix_apply, mul_comm]
        _ = l (∑ i, (b.repr w i) • b i) := by simp
        _ = l w := by rw [b.sum_repr]
    | exact?
  have htrace (c : ℝ) (A : V₃ →L[ℝ] V₃) (l : V₃ →L[ℝ] ℝ) (w : V₃) :
      (c • A + l.smulRight w).trace ℝ V₃ = c * A.trace ℝ V₃ + l w := by
    change LinearMap.trace ℝ V₃ (c • A.toLinearMap + (l.smulRight w).toLinearMap) = _
    rw [map_add, map_smul, hrank] <;> rfl
  have hn (a : V₃) : HasFDerivAt (fun z : V₃ => ‖z‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ a) a := by
    first
    | simpa [two_smul] using (hasStrictFDerivAt_norm_sq a).hasFDerivAt
    | simpa [two_smul] using (hasFDerivAt_norm_sq a)
    | let B : V₃ →L[ℝ] V₃ →L[ℝ] ℝ := innerSL ℝ
      have hB : HasFDerivAt (fun z => B z) B a := B.hasFDerivAt
      have hI : HasFDerivAt (fun z : V₃ => z) (ContinuousLinearMap.id ℝ V₃) a :=
        hasFDerivAt_id a
      have hII := hB.clm_apply hI
      have hh : (fun z : V₃ => B z z) = (fun z : V₃ => ‖z‖ ^ 2) := by
        funext z
        change ⟪z, z⟫_ℝ = ‖z‖ ^ 2
        apply real_inner_self_eq_norm_sq
      rw [← hh]
      convert hII using 1
      ext w
      first
      | change 2 * ⟪a, w⟫_ℝ = ⟪a, w⟫_ℝ + ⟪w, a⟫_ℝ
        rw [two_mul, real_inner_comm w a]
      | change 2 * ⟪a, w⟫_ℝ = ⟪w, a⟫_ℝ + ⟪a, w⟫_ℝ
        rw [two_mul, real_inner_comm w a]
  have htime : HasDerivWithinAt (fun s => ‖v x s‖ ^ 2)
      (2 * ⟪v x t, derivWithin (v x ·) (Ici 0) t⟫_ℝ) (Ici 0) t := by
    first
    | exact hvt.hasDerivWithinAt.norm_sq
    | simpa [Function.comp_def, smul_eq_mul] using
        (hn (v x t)).comp_hasDerivWithinAt t hvt.hasDerivWithinAt
  have hp2 : HasFDerivAt (fun y => 2 * p y t)
      ((2 : ℝ) • fderiv ℝ (p · t) x) x := by
    first
    | exact hpx.hasFDerivAt.const_smul (2 : ℝ)
    | exact hpx.hasFDerivAt.const_mul (2 : ℝ)
  have hflux := ((((hn (v x t)).comp x hvx.hasFDerivAt).add hp2).smul hvx.hasFDerivAt)
  have hfd := hflux.fderiv
  change fderiv ℝ (fun y => (‖v y t‖ ^ 2 + 2 * p y t) • v y t) x = _ at hfd
  have hg : ⟪v x t, gradient (p · t) x⟫_ℝ = fderiv ℝ (p · t) x (v x t) := by
    rw [real_inner_comm]
    change (InnerProductSpace.toDual ℝ V₃ (gradient (p · t) x)) (v x t) = _
    simp [gradient]
  have he := congrArg (fun z : V₃ => ⟪v x t, z⟫_ℝ) heq
  simp only [inner_add_right, inner_neg_right, hg] at he
  rw [htime.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  unfold divR at hdiv ⊢
  rw [hfd, htrace, hdiv, mul_zero, zero_add]
  change 2 * ⟪v x t, derivWithin (v x ·) (Ici 0) t⟫_ℝ +
    (2 * ⟪v x t, fderiv ℝ (v · t) x (v x t)⟫_ℝ +
      2 * fderiv ℝ (p · t) x (v x t)) = 0
  linarith



end Problem
