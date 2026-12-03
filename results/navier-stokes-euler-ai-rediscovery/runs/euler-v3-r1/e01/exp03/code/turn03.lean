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


namespace PressureGlue

open ContDiff Set MeasureTheory Filter
open scoped Topology

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem normalized_smooth {s : Set ℝ} (p : X → ℝ → ℝ)
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ s)) :
    ContDiffOn ℝ ∞ (↿(fun (x : X) (t : ℝ) => p x t - p 0 t)) (univ ×ˢ s) := by
  have hc : ContDiff ℝ ∞ (fun w : X × ℝ => ((0 : X), w.2)) :=
    contDiff_const.prodMk contDiff_snd
  exact hp.sub (hp.comp hc.contDiffOn (fun w hw => ⟨mem_univ _, hw.2⟩))

theorem spatial_diff {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (p : X → ℝ → ℝ)
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ s)) : Differentiable ℝ (p · t) := by
  have hc : ContDiff ℝ ∞ (fun x : X => (x, t)) := contDiff_id.prodMk contDiff_const
  have h : ContDiffOn ℝ ∞ (p · t) univ :=
    hp.comp hc.contDiffOn (fun x _ => ⟨mem_univ _, ht⟩)
  exact (contDiffOn_univ.mp h).differentiable (by simp)

theorem normalized_gradient (p : X → ℝ) (c : ℝ) (x : X) (hp : Differentiable ℝ p) :
    gradient (fun y => p y - c) x = gradient p x := by
  simp [gradient, fderiv_sub (hp x) (differentiableAt_const c)]

theorem fderiv_eq_of_gradient_eq {p q : X → ℝ} {x : X}
    (h : gradient p x = gradient q x) : fderiv ℝ p x = fderiv ℝ q x := by
  simpa [gradient] using congrArg (InnerProductSpace.toDual ℝ X) h

#check Convex.is_const_of_fderivWithin_eq_zero
#check Convex.eqOn_of_fderivWithin_eq
#check eq_of_fderiv_eq
#check EulerPatch.global_iff_compatible

end PressureGlue



end Problem
