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


namespace Viscosity

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev H : Set (X × ℝ) := Set.univ ×ˢ Set.Ici 0

noncomputable def timeMap (a : ℝ) : (X × ℝ) →L[ℝ] (X × ℝ) :=
  (ContinuousLinearMap.fst ℝ X ℝ).prod (a • ContinuousLinearMap.snd ℝ X ℝ)

@[simp] theorem timeMap_apply (a : ℝ) (z : X × ℝ) :
    timeMap a z = (z.1, a * z.2) := rfl

theorem maps_timeMap {a : ℝ} (ha : 0 ≤ a) : Set.MapsTo (timeMap a) H H := by
  intro z hz
  exact ⟨Set.mem_univ _, mul_nonneg ha hz.2⟩

theorem uniqueH : UniqueDiffOn ℝ H :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici (0 : ℝ))

theorem timeMap_norm_le (a : ℝ) : ‖timeMap a‖ ≤ max 1 ‖a‖ := by
  have hM : (0 : ℝ) ≤ max 1 ‖a‖ := zero_le_one.trans (le_max_left _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro z
  change max ‖z.1‖ ‖a * z.2‖ ≤ max 1 ‖a‖ * max ‖z.1‖ ‖z.2‖
  rw [norm_mul]
  apply max_le
  · calc
      ‖z.1‖ = 1 * ‖z.1‖ := (one_mul _).symm
      _ ≤ _ := mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) hM
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) hM

theorem reweight {ν r s K C : ℝ} (hν : 0 < ν) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hC : 0 ≤ C) :
    C / (1 + r + s / ν) ^ (max K 0) ≤
      (C * (max 1 ν) ^ (max K 0)) / (1 + r + s) ^ K := by
  have hA : 0 ≤ 1 + r + s / ν := by positivity
  have hM : 0 ≤ max 1 ν := zero_le_one.trans (le_max_left _ _)
  have hbase : 1 + r + s ≤ max 1 ν * (1 + r + s / ν) := by
    calc
      1 + r + s = 1 * (1 + r) + ν * (s / ν) := by field_simp [ne_of_gt hν] <;> ring
      _ ≤ max 1 ν * (1 + r) + max 1 ν * (s / ν) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hs hν.le))
      _ = _ := by ring
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by positivity) _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  calc
    (1 + r + s) ^ K ≤ (1 + r + s) ^ (max K 0) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
    _ ≤ (max 1 ν * (1 + r + s / ν)) ^ (max K 0) :=
      Real.rpow_le_rpow (by positivity) hbase (le_max_right _ _)
    _ = _ := Real.mul_rpow hM hA

#find iteratedFDerivWithin _ _ _ _ _ = ContinuousMultilinearMap.compContinuousLinearMap _ _
#find ‖ContinuousMultilinearMap.compContinuousLinearMap _ _‖ ≤ _
#find iteratedFDerivWithin ℝ _ _ _ _ = (_ : ℝ) • _
#find iteratedFDeriv ℝ _ _ _ = (_ : ℝ) • _

end Viscosity



end Problem
