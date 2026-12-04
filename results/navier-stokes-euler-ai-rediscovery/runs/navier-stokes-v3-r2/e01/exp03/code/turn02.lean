import Mathlib

namespace Problem

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

noncomputable
def divR (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (fderiv ℝ v x).trace ℝ (EuclideanSpace ℝ (Fin 3))

structure AdmissibleInit (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiff ℝ ∞ u₀
  div_free : ∀ x, divR u₀ x = 0
  decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖) ^ K

structure AdmissibleForce
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiffOn ℝ ∞ (↿f) (Set.univ ×ˢ Set.Ici 0)
  decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ∀ t ≥ 0,
    ‖iteratedFDerivWithin ℝ m (↿f) (Set.univ ×ˢ Set.Ici 0) (x, t)‖ ≤ C / (1 + ‖x‖ + t) ^ K

structure NSGlobalSol (nu : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop where
  equation : ∀ x, ∀ t ≥ 0,
    derivWithin (v x ·) (Set.Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      nu • Δ (v · t) x - gradient (p · t) x + f x t
  div_free : ∀ x, ∀ t ≥ 0, divR (v · t) x = 0
  initial_condition : ∀ x, v x 0 = u₀ x
  velocity_smooth : ContDiffOn ℝ ∞ (↿v) (Set.univ ×ˢ Set.Ici 0)
  pressure_smooth : ContDiffOn ℝ ∞ (↿p) (Set.univ ×ˢ Set.Ici 0)
  square_integrable : ∀ t ≥ 0, MemLp (‖v · t‖) 2
  bounded_energy : ∃ E : ℝ, ∀ t ≥ 0, (∫ x : EuclideanSpace ℝ (Fin 3), ‖v x t‖ ^ 2) < E

def P : Prop :=
  ∀ nu : ℝ, nu > 0 →
    ∀ (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)),
    AdmissibleInit u₀ → AdmissibleForce f → ∃ v p, NSGlobalSol nu u₀ f v p


private abbrev X := EuclideanSpace ℝ (Fin 3)

private noncomputable def wt {Y : Type*} [NormedAddCommGroup Y] (y : Y) : ℝ :=
  ((1 + ‖y‖)^2)⁻¹

private theorem force_separated {f : X → ℝ → X} (hf : AdmissibleForce f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, 0 ≤ t →
      ‖f x t‖ ≤ C / (1 + ‖x‖)^2 / (1 + t)^2 := by
  obtain ⟨C, h⟩ := hf.decay 0 4
  have hpow (z : ℝ) : z ^ (4 : ℝ) = z ^ (4 : ℕ) := Real.rpow_natCast z 4
  have h₄ (x : X) (t : ℝ) (ht : 0 ≤ t) :
      ‖f x t‖ ≤ C / (1 + ‖x‖ + t)^4 := by
    have hh := h x t ht
    rw [norm_iteratedFDerivWithin_zero, hpow] at hh
    exact hh
  have hC : 0 ≤ C :=
    (norm_nonneg (f 0 0)).trans (by simpa using h₄ 0 0 le_rfl)
  refine ⟨C, hC, fun x t ht => (h₄ x t ht).trans ?_⟩
  rw [div_div]
  apply div_le_div_of_nonneg_left hC (by positivity)
  calc
    (1 + ‖x‖)^2 * (1 + t)^2 = ((1 + ‖x‖) * (1 + t))^2 := by ring
    _ ≤ ((1 + ‖x‖ + t)^2)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [norm_nonneg x, mul_nonneg (norm_nonneg x) ht,
        sq_nonneg ‖x‖, sq_nonneg t]
    _ = _ := by ring

private theorem space_weight : Integrable (fun x : X => wt x ^ 2) := by
  have hd : (Module.finrank ℝ X : ℝ) < 4 := by norm_num [X]
  refine (integrable_one_add_norm (μ := (volume : Measure X)) hd).congr
    (Filter.Eventually.of_forall fun x => ?_)
  change (1 + ‖x‖) ^ (-(4 : ℝ)) = ((1 + ‖x‖)^2)⁻¹ ^ 2
  rw [Real.rpow_neg (by positivity), show (1 + ‖x‖) ^ (4 : ℝ) = _ from
    Real.rpow_natCast (1 + ‖x‖) 4, inv_pow, ← pow_mul]

private theorem time_weight : Integrable (fun t : ℝ => wt t) := by
  have hd : (Module.finrank ℝ ℝ : ℝ) < 2 := by norm_num
  refine (integrable_one_add_norm (μ := (volume : Measure ℝ)) hd).congr
    (Filter.Eventually.of_forall fun t => ?_)
  change (1 + ‖t‖) ^ (-(2 : ℝ)) = ((1 + ‖t‖)^2)⁻¹
  rw [Real.rpow_neg (by positivity), show (1 + ‖t‖) ^ (2 : ℝ) = _ from
    Real.rpow_natCast (1 + ‖t‖) 2]

private theorem slice_sq {g : X → X} (hg : Continuous g) {D : ℝ}
    (h : ∀ x, ‖g x‖ ≤ D * wt x) :
    Integrable (fun x => ‖g x‖^2) ∧
    (∫ x, ‖g x‖^2) ≤ D^2 * ∫ x : X, wt x ^ 2 := by
  have hm := space_weight.const_mul (D^2)
  have hl (x : X) : ‖g x‖^2 ≤ D^2 * wt x^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h x) _
  have hi : Integrable (fun x => ‖g x‖^2) :=
    hm.mono' (hg.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] using hl x)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ x : X, D^2 * wt x^2 := integral_mono hi hm hl
    _ = _ := integral_const_mul _ _

private theorem initial_L2 {u : X → X} (hu : AdmissibleInit u) : MemLp u 2 := by
  obtain ⟨D, h⟩ := hu.decay 0 2
  apply (memLp_two_iff_integrable_sq_norm hu.smooth.continuous.aestronglyMeasurable).2
  refine (slice_sq hu.smooth.continuous (D := D) ?_).1
  intro x
  have hh := h x
  rw [norm_iteratedFDeriv_zero, show (1 + ‖x‖) ^ (2 : ℝ) = _ from
    Real.rpow_natCast (1 + ‖x‖) 2, div_eq_mul_inv] at hh
  exact hh

private theorem force_abs_cont {f : X → ℝ → X} (hf : AdmissibleForce f) :
    Continuous (fun z : X × ℝ => f z.1 |z.2|) := by
  exact hf.smooth.continuousOn.comp_continuous (g := fun z : X × ℝ => (z.1, |z.2|))
    (by fun_prop) (fun z => ⟨Set.mem_univ _, abs_nonneg _⟩)

#check ContinuousOn.comp_continuous
#check Real.continuous_sqrt
#check AEStronglyMeasurable.congr
#check IntegrableOn.congr_fun
#check ae_restrict_mem
#check Real.sqrt_mul
#check intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
#check AbsolutelyContinuousOnInterval.integral_deriv_eq_sub
#check intervalIntegral.integral_hasDerivAt_right
#check intervalIntegral.integral_hasDerivAt_right_ae



end Problem
