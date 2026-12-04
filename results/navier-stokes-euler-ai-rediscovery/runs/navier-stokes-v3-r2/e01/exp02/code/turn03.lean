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


#check HasCompactSupport.iteratedFDeriv
#check ContDiff.continuous_iteratedFDeriv
#check ContDiff.contDiff_fderiv
#check ContDiff.contDiff_fderiv_apply
#check ContDiff.isSymmSndFDerivAt
#check ContDiffAt.isSymmSndFDerivAt
#check IsSymmSndFDerivAt
#check HasCompactSupport.fderiv
#check HasCompactSupport.clm_apply
#check HasCompactSupport.smul_left
#check HasCompactSupport.smul_right
#check IsCompact.bddAbove_image
#check EuclideanSpace.basisFun
#check EuclideanSpace.single
#check LinearMap.trace_smulRight
#check LinearMap.trace_add
#check LinearMap.trace_sub
#check LinearMap.trace_eq_matrix_trace
#check HasFDerivAt.smul_const
#check HasFDerivAt.clm_apply
#check ContinuousLinearMap.apply
#check ContinuousLinearMap.comp_apply
#check fderiv_fun_sub
#check fderiv_sub
#check iteratedFDeriv_zero_eq_comp
#check image_eq_zero_of_notMem_tsupport

private abbrev V := EuclideanSpace ℝ (Fin 3)

private theorem compact_decay (u : V → V) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (m : ℕ) (K : ℝ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u x‖ ≤ C / (1 + ‖x‖) ^ K := by
  let g := iteratedFDeriv ℝ m u
  have hg : Continuous g := hu.continuous_iteratedFDeriv (by simp)
  have hcg : HasCompactSupport g := by
    dsimp [g]
    exact?
  have hpow (x : V) : 0 < (1 + ‖x‖) ^ K :=
    Real.rpow_pos_of_pos (by positivity) _
  have hweight : Continuous (fun x : V => (1 + ‖x‖) ^ K) := by
    apply Continuous.rpow_const (by fun_prop)
    exact fun x => Or.inl (ne_of_gt (by positivity))
  obtain ⟨C, hC⟩ := hcg.bddAbove_image (hg.norm.mul hweight).continuousOn
  refine ⟨max 0 C, fun x => (le_div_iff₀ (hpow x)).mpr ?_⟩
  change ‖g x‖ * (1 + ‖x‖) ^ K ≤ max 0 C
  by_cases hx : x ∈ tsupport g
  · exact (hC ⟨x, hx, rfl⟩).trans (le_max_right ..)
  · have hz : g x = 0 := by
      by_contra hn
      exact hx (subset_closure hn)
    simpa [hz] using (le_max_left (0:ℝ) C)



end Problem
