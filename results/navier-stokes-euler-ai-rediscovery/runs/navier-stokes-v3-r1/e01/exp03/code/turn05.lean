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


namespace RotationCheck

open Filter
open scoped Topology

abbrev V := EuclideanSpace ℝ (Fin 3)

noncomputable def axes : OrthonormalBasis (Fin 3) ℝ V :=
  EuclideanSpace.basisFun _ _

theorem axes_inner (i j : Fin 3) :
    inner ℝ (axes i) (axes j) = if i = j then 1 else 0 := by
  exact (orthonormal_iff_ite.mp axes.orthonormal) i j

noncomputable def spin : V →L[ℝ] V :=
  ((InnerProductSpace.toDual ℝ V) (axes 0)).smulRight (axes 1) -
  ((InnerProductSpace.toDual ℝ V) (axes 1)).smulRight (axes 0)

theorem spin_axes : spin (axes 0) = axes 1 ∧ spin (axes 1) = -axes 0 := by
  constructor
  · change inner ℝ (axes 0) (axes 0) • axes 1 -
        inner ℝ (axes 1) (axes 0) • axes 0 = axes 1
    norm_num [axes_inner]
  · change inner ℝ (axes 0) (axes 1) • axes 1 -
        inner ℝ (axes 1) (axes 1) • axes 0 = -axes 0
    norm_num [axes_inner]

theorem core_skew {R : V → V}
    (hR : R =ᶠ[𝓝 (0 : V)] fun z => spin z + spin (spin z)) :
    inner ℝ (fderiv ℝ R 0 (axes 0)) (axes 1) -
      inner ℝ (fderiv ℝ R 0 (axes 1)) (axes 0) = 2 := by
  have hlin : HasFDerivAt (fun z : V => spin z + spin (spin z))
      (spin + spin.comp spin) 0 :=
    spin.hasFDerivAt.add (spin.hasFDerivAt.comp 0 spin.hasFDerivAt)
  rw [(hlin.congr_of_eventuallyEq hR).fderiv]
  change inner ℝ (spin (axes 0) + spin (spin (axes 0))) (axes 1) -
      inner ℝ (spin (axes 1) + spin (spin (axes 1))) (axes 0) = 2
  obtain ⟨h0, h1⟩ := spin_axes
  norm_num [h0, h1, map_neg, inner_add_left, inner_neg_left, axes_inner]

-- Write the spatial Laplacian as the orthonormal trace of the second derivative.
noncomputable def residual (ν : ℝ) (U : V → V) (z : V) : V :=
  (2 : ℝ)⁻¹ • (U z + fderiv ℝ U z z) + fderiv ℝ U z (U z) -
    ν • (∑ i : Fin 3, fderiv ℝ (fderiv ℝ U) z (axes i) (axes i))

theorem residual_core (ν : ℝ) {U : V → V} (hU : U =ᶠ[𝓝 (0 : V)] ⇑spin) :
    residual ν U =ᶠ[𝓝 (0 : V)] fun z => spin z + spin (spin z) := by
  have hD : fderiv ℝ U =ᶠ[𝓝 (0 : V)] fun _ => spin := by
    filter_upwards [eventually_eventually_nhds.mpr hU] with z hz
    exact (spin.hasFDerivAt.congr_of_eventuallyEq hz).fderiv
  have hDD : fderiv ℝ (fderiv ℝ U) =ᶠ[𝓝 (0 : V)] fun _ => 0 := by
    filter_upwards [eventually_eventually_nhds.mpr hD] with z hz
    exact ((hasFDerivAt_const (𝕜 := ℝ) spin z).congr_of_eventuallyEq hz).fderiv
  have half_double (w : V) : (2 : ℝ)⁻¹ • (w + w) = w := by
    rw [← two_smul ℝ w, smul_smul]
    norm_num
  filter_upwards [hU, hD, hDD] with z hz hd hdd
  simp [residual, hz, hd, hdd, half_double]

theorem rotating_profile_test (ν : ℝ) {U : V → V}
    (hU : U =ᶠ[𝓝 (0 : V)] ⇑spin) :
    inner ℝ (fderiv ℝ (residual ν U) 0 (axes 0)) (axes 1) -
      inner ℝ (fderiv ℝ (residual ν U) 0 (axes 1)) (axes 0) = 2 :=
  core_skew (residual_core ν hU)

end RotationCheck



end Problem
