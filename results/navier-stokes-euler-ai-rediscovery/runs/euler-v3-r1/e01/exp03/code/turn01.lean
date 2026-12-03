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


open Filter
open scoped Topology

abbrev GlueSpace := EuclideanSpace ℝ (Fin 3)

def glueHorizon (n : ℕ) : Set ℝ := Ici 0 ∩ Iio ((n : ℝ) + 1)

theorem glueHorizon_germ {n : ℕ} {t : ℝ} (ht : t ∈ glueHorizon n) :
    glueHorizon n =ᶠ[𝓝 t] Ici 0 := by
  filter_upwards [Iio_mem_nhds ht.2] with s hs
  apply propext
  exact ⟨fun h => h.1, fun h => ⟨h, hs⟩⟩

theorem glueStrip_germ {n : ℕ} {z : GlueSpace × ℝ} (ht : z.2 ∈ glueHorizon n) :
    ((univ : Set GlueSpace) ×ˢ glueHorizon n) =ᶠ[𝓝 z]
      ((univ : Set GlueSpace) ×ˢ Ici 0) := by
  have h : {w : GlueSpace × ℝ | w.2 < (n : ℝ) + 1} ∈ 𝓝 z :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds ht.2
  filter_upwards [h] with w hw
  apply propext
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hw⟩⟩

#check derivWithin_congr_set
#check derivWithin_congr
#check ContDiffWithinAt.congr_set
#check ContDiffWithinAt.congr_of_eventuallyEq
#check ContDiffOn.congr
#check ContDiffOn.mono
#check Nat.le_ceil
#check exists_nat_gt



end Problem
