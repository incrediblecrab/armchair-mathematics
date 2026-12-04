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

private theorem force_separated {f : X → ℝ → X} (hf : AdmissibleForce f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, 0 ≤ t →
      ‖f x t‖ ≤ C / (1 + ‖x‖)^2 / (1 + t)^2 := by
  obtain ⟨C, h⟩ := hf.decay 0 4
  have h₄ (x : X) (t : ℝ) (ht : 0 ≤ t) :
      ‖f x t‖ ≤ C / (1 + ‖x‖ + t)^4 := by
    simpa using h x t ht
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

#find Integrable (fun x : _ => (1 + ‖x‖) ^ (_ : ℝ)) _
#find Integrable (fun x : _ => (1 + ‖x‖)⁻¹ ^ (_ : ℕ)) _
#check MeasureTheory.Measure.HasTemperateGrowth
#check integral_prod_left
#check StronglyMeasurable.integral_prod_left'
#check StronglyMeasurable.integral_prod_right'
#check Integrable.mono'
#check MemLp.of_le
#check memLp_two_iff_integrable_sq_norm
#check integrableOn_Ioi_rpow_of_lt
#check norm_iteratedFDerivWithin_zero



end Problem
