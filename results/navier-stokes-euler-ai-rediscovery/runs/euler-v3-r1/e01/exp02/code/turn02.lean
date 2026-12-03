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


open MeasureTheory
private abbrev SimSpace := EuclideanSpace ℝ (Fin 3)

theorem similarity_derivative (U : SimSpace → SimSpace) (A k : ℝ) (x e : SimSpace)
    (hU : DifferentiableAt ℝ U (k • x)) :
    fderiv ℝ (fun y => A • U (k • y)) x e =
      (A * k) • fderiv ℝ U (k • x) e := by
  have hd : HasFDerivAt (fun y => A • U (k • y))
      (A • (fderiv ℝ U (k • x)).comp (k • ContinuousLinearMap.id ℝ SimSpace)) x :=
    (hU.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul k)).const_smul A
  rw [hd.fderiv]
  simp [smul_smul]

private noncomputable def simHelDensity (U : SimSpace → SimSpace) (x : SimSpace) : ℝ :=
  let e := EuclideanSpace.basisFun ℝ (Fin 3)
  let d := fderiv ℝ U x
  U x 0 * (d (e 1) 2 - d (e 2) 1) +
  U x 1 * (d (e 2) 0 - d (e 0) 2) +
  U x 2 * (d (e 0) 1 - d (e 1) 0)

theorem similarity_helicity_density (U : SimSpace → SimSpace) (A k : ℝ)
    (x : SimSpace) (hU : DifferentiableAt ℝ U (k • x)) :
    simHelDensity (fun y => A • U (k • y)) x = A^2 * k * simHelDensity U (k • x) := by
  simp only [simHelDensity, similarity_derivative U A k x _ hU, PiLp.smul_apply, smul_eq_mul]
  ring

#find (∫ x : EuclideanSpace ℝ (Fin 3), (_ : EuclideanSpace ℝ (Fin 3) → ℝ) ((_ : ℝ) • x)) = _
#find (∫ x : EuclideanSpace ℝ (Fin 3), (_ : EuclideanSpace ℝ (Fin 3) → ℝ) ((_ : ℝ) • x) ∂_) = _
#check MeasureTheory.Measure.addHaar_preimage_smul
#check MeasureTheory.Measure.map_addHaar_smul
#check MeasureTheory.integral_comp_smul
#check MeasureTheory.integral_comp_mul_left
#check MeasureTheory.integral_const_mul
#check Real.rpow_natCast_mul
#check Real.rpow_mul
#check finrank_euclideanSpace



end Problem
