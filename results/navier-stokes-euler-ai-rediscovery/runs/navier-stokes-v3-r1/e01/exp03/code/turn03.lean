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


abbrev ScrV := EuclideanSpace ℝ (Fin 3)
abbrev ScrH : Set (ScrV × ℝ) := Set.univ ×ˢ Set.Ici 0

#check ContDiffAt.isSymmSndFDerivAt
#check ContDiff.fderiv_right
#check InnerProductSpace.toDual
#check HasFDerivAt.prodMk
#check HasFDerivAt.const_smul
#check HasFDerivWithinAt.comp
#check hasFDerivWithinAt_univ

theorem scr_pressure_deriv {q : ScrV → ℝ} (hq : ContDiff ℝ 2 q) (y : ScrV) :
    HasFDerivAt (gradient q)
      ((InnerProductSpace.toDual ℝ ScrV).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ q) y)) y := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ q) := by
    first
    | exact hq.fderiv_right (by norm_num)
    | exact (contDiff_succ_iff_fderiv.mp hq).2.2
    | exact?
  exact (InnerProductSpace.toDual ℝ ScrV).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
    y ((h1.differentiable (by norm_num) y).hasFDerivAt)

theorem scr_pressure_symm {q : ScrV → ℝ} (hq : ContDiff ℝ 2 q) (y a b : ScrV) :
    inner ℝ (fderiv ℝ (gradient q) y a) b =
      inner ℝ (fderiv ℝ (gradient q) y b) a := by
  have hsymm : IsSymmSndFDerivAt ℝ q y := by
    first
    | apply hq.contDiffAt.isSymmSndFDerivAt <;> norm_num
    | exact?
  rw [(scr_pressure_deriv hq y).fderiv]
  change (InnerProductSpace.toDual ℝ ScrV
      ((InnerProductSpace.toDual ℝ ScrV).symm (fderiv ℝ (fderiv ℝ q) y a))) b =
    (InnerProductSpace.toDual ℝ ScrV
      ((InnerProductSpace.toDual ℝ ScrV).symm (fderiv ℝ (fderiv ℝ q) y b))) a
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hsymm a b

noncomputable def scrLift (d : ℝ) : ScrV →L[ℝ] ScrV × ℝ :=
  (d • ContinuousLinearMap.id ℝ ScrV).prod (0 : ScrV →L[ℝ] ℝ)

theorem scr_force_deriv {f : ScrV → ℝ → ScrV} (hf : AdmissibleForce f)
    (d t : ℝ) (ht : 0 ≤ t) (y : ScrV) :
    HasFDerivAt (fun z : ScrV => f (d • z) t)
      ((fderivWithin ℝ (↿f) ScrH (d • y, t)).comp (scrLift d)) y := by
  have hx : (d • y, t) ∈ ScrH := ⟨Set.mem_univ _, ht⟩
  have hD := (hf.smooth.differentiableOn (by norm_num) _ hx).hasFDerivWithinAt
  have hscale : HasFDerivAt (fun z : ScrV => d • z) (d • ContinuousLinearMap.id ℝ ScrV) y :=
    (hasFDerivAt_id y).const_smul d
  have hpair : HasFDerivAt (fun z : ScrV => (d • z, t)) (scrLift d) y :=
    hscale.prodMk (hasFDerivAt_const t y)
  have hmaps : Set.MapsTo (fun z : ScrV => (d • z, t)) Set.univ ScrH :=
    fun z _ => ⟨Set.mem_univ _, ht⟩
  exact hasFDerivWithinAt_univ.mp (hD.comp y hpair.hasFDerivWithinAt hmaps)



end Problem
