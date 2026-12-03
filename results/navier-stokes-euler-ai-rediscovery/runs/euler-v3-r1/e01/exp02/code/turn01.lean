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


theorem similarity_power_rigidity {r s q C : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) (hC : C ≠ 0)
    (h : r ^ q * C = s ^ q * C) : q = 0 := by
  have hp : r ^ q = s ^ q := mul_right_cancel₀ hC h
  have hl := congrArg Real.log hp
  rw [Real.log_rpow hr, Real.log_rpow hs] at hl
  have hn : Real.log r - Real.log s ≠ 0 := by
    intro hz
    have he := congrArg Real.exp (sub_eq_zero.mp hz)
    rw [Real.exp_log hr, Real.exp_log hs] at he
    exact hrs he
  have hz : q * (Real.log r - Real.log s) = 0 := by
    rw [mul_sub, hl, sub_self]
  exact (mul_eq_zero.mp hz).resolve_right hn

theorem similarity_energy_exponents {a b r s E : ℝ}
    (hab : a + b = 1) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s)
    (hE : E ≠ 0)
    (h : r ^ (3*b - 2*a) * E = s ^ (3*b - 2*a) * E) :
    a = 3/5 ∧ b = 2/5 ∧ 2*b - 2*a = -(2/5) := by
  have hz := similarity_power_rigidity hr hs hrs hE h
  exact ⟨by linarith, by linarith, by linarith⟩

theorem similarity_conserved_helicity_zero {a b r s E H : ℝ}
    (hab : a + b = 1) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s)
    (hE : E ≠ 0)
    (h₁ : r ^ (3*b - 2*a) * E = s ^ (3*b - 2*a) * E)
    (h₂ : r ^ (2*b - 2*a) * H = s ^ (2*b - 2*a) * H) : H = 0 := by
  have he := (similarity_energy_exponents hab hr hs hrs hE h₁).2.2
  by_contra hn
  have hh := similarity_power_rigidity hr hs hrs hn h₂
  linarith

#find (∫ x : EuclideanSpace ℝ (Fin 3), _ ((_ : ℝ) • x) ∂_) = _
#find (∫ x : EuclideanSpace ℝ (Fin 3), _ ((_ : ℝ) • x)) = _



end Problem
