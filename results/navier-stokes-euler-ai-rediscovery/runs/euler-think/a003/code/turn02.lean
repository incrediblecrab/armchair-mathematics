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

open scoped ENNReal Interval

theorem energyFlux_integrable_on_slab
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : EuclideanSpace ℝ (Fin 3) → ℝ → E}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {T : ℝ} (hT : 0 ≤ T)
    (hv : MemLp (↿v) 3 (volume.prod (volume.restrict (Ioc 0 T))))
    (hp : MemLp (↿p) (ENNReal.ofReal ((3 : ℝ) / 2))
      (volume.prod (volume.restrict (Ioc 0 T)))) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 3) × ℝ =>
      (‖v z.1 z.2‖ ^ 2 + 2 * p z.1 z.2) • v z.1 z.2)
      (volume.prod (volume.restrict (Ioc 0 T))) ∧
    Integrable (fun x => ∫ t in (0 : ℝ)..T,
      (‖v x t‖ ^ 2 + 2 * p x t) • v x t) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    volume.prod (volume.restrict (Ioc 0 T))
  let V := Function.uncurry v
  let Q := Function.uncurry p
  change MemLp V 3 μ at hv
  change MemLp Q (ENNReal.ofReal ((3 : ℝ) / 2)) μ at hp
  have hV : Integrable (fun z => ‖V z‖ ^ (3 : ℕ)) μ := by
    have H : Integrable (fun z => ‖V z‖ ^ (3 : ℝ≥0∞).toReal) μ := by
      apply hv.integrable_norm_rpow <;> norm_num
    have he : (3 : ℝ≥0∞).toReal = ((3 : ℕ) : ℝ) := by norm_num
    simpa only [he, Real.rpow_natCast] using H
  have hQ : Integrable (fun z => ‖Q z‖ ^ ((3 : ℝ) / 2)) μ := by
    have H : Integrable
        (fun z => ‖Q z‖ ^ (ENNReal.ofReal ((3 : ℝ) / 2)).toReal) μ := by
      apply hp.integrable_norm_rpow <;> norm_num [ENNReal.ofReal_eq_zero]
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2)] using H
  have mixed (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      a * b ≤ a ^ ((3 : ℝ) / 2) + b ^ 3 := by
    by_cases h : a ≤ b ^ 2
    · calc
        a * b ≤ b ^ 2 * b := mul_le_mul_of_nonneg_right h hb
        _ = b ^ 3 := by ring
        _ ≤ _ := le_add_of_nonneg_left (Real.rpow_nonneg ha _)
    · have hlt : b ^ 2 < a := lt_of_not_ge h
      have hba : b ≤ Real.sqrt a := by
        simpa only [Real.sqrt_sq hb] using Real.sqrt_le_sqrt hlt.le
      have hs : a * Real.sqrt a = a ^ ((3 : ℝ) / 2) := by
        calc
          a * Real.sqrt a = a ^ (1 : ℝ) * a ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_one, Real.sqrt_eq_rpow]
          _ = a ^ (1 + 1 / 2 : ℝ) :=
            (Real.rpow_add (lt_of_le_of_lt (sq_nonneg b) hlt) _ _).symm
          _ = _ := by norm_num
      rw [← hs]
      exact (mul_le_mul_of_nonneg_left hba ha).trans
        (le_add_of_nonneg_right (pow_nonneg hb 3))
  let J := fun z : EuclideanSpace ℝ (Fin 3) × ℝ =>
    (‖V z‖ ^ 2 + 2 * Q z) • V z
  have hJ : Integrable J μ := by
    apply ((hV.const_mul 3).add (hQ.const_mul 2)).mono'
    · have htwo : AEStronglyMeasurable
          (fun _ : EuclideanSpace ℝ (Fin 3) × ℝ => (2 : ℝ)) μ :=
        aestronglyMeasurable_const
      have hN := hv.aestronglyMeasurable.norm
      have hm := (((hN.mul hN).add (htwo.mul hp.aestronglyMeasurable)).smul
        hv.aestronglyMeasurable)
      apply hm.congr
      apply Filter.Eventually.of_forall
      intro z
      change (‖V z‖ * ‖V z‖ + 2 * Q z) • V z =
        (‖V z‖ ^ 2 + 2 * Q z) • V z
      rw [pow_two]
    · apply Filter.Eventually.of_forall
      intro z
      change ‖(‖V z‖ ^ 2 + 2 * Q z) • V z‖ ≤
        3 * ‖V z‖ ^ 3 + 2 * ‖Q z‖ ^ ((3 : ℝ) / 2)
      rw [norm_smul]
      have hcoef : ‖‖V z‖ ^ 2 + 2 * Q z‖ ≤ ‖V z‖ ^ 2 + 2 * ‖Q z‖ := by
        calc
          ‖‖V z‖ ^ 2 + 2 * Q z‖ ≤ ‖‖V z‖ ^ 2‖ + ‖2 * Q z‖ := norm_add_le _ _
          _ = _ := by
            rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul,
              Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith only [mul_le_mul_of_nonneg_right hcoef (norm_nonneg (V z)),
        mixed ‖Q z‖ ‖V z‖ (norm_nonneg _) (norm_nonneg _)]
  change Integrable J (volume.prod (volume.restrict (Ioc 0 T))) at hJ
  refine ⟨hJ, ?_⟩
  simp only [intervalIntegral.integral_of_le hT]
  first
  | exact hJ.integral_prod_left
  | exact hJ.integral_prod_right



end Problem
