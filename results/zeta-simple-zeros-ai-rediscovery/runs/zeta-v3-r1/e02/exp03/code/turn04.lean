import Mathlib

namespace Problem

open Complex Set

noncomputable section

def IsNontrivialZero (ρ : ℂ) : Prop := riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

def zetaZeroOrder (ρ : ℂ) : ℕ := (analyticOrderAt riemannZeta ρ).toNat

def nontrivialZerosUpTo (T : ℝ) : Set ℂ := {ρ | IsNontrivialZero ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T}

def zeroCount (T : ℝ) : ℕ := ∑ᶠ ρ ∈ nontrivialZerosUpTo T, zetaZeroOrder ρ

def simpleCriticalZeroCount (T : ℝ) : ℕ :=
  {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1}.ncard

def SimpleCriticalLowerDensityAtLeast (κ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ T in Filter.atTop, (κ - ε) * (zeroCount T : ℝ) ≤ simpleCriticalZeroCount T

end


-- from e01/library/l00
theorem density_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) : SimpleCriticalLowerDensityAtLeast κ := by
  intro ε hε
  apply Filter.Eventually.of_forall
  intro T
  have hmul : (κ - ε) * (zeroCount T : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hκ.trans hε.le)) (Nat.cast_nonneg _)
  exact hmul.trans (Nat.cast_nonneg _)

theorem reflection_mem_disk_iff {c z : ℂ} {r : ℝ} (hc : c.re = 1 / 2) :
    1 - (starRingEnd ℂ) z ∈ Metric.ball c r ↔ z ∈ Metric.ball c r := by
  have he : (1 - (starRingEnd ℂ) z) - c = -((starRingEnd ℂ) (z - c)) := by
    apply Complex.ext <;> simp <;> linarith
  simp only [Metric.mem_ball, dist_eq_norm, he, norm_neg, Complex.norm_conj]

#check riemannZeta_one_sub
#find riemannZeta ((starRingEnd ℂ) _) = _
#find (starRingEnd ℂ) (riemannZeta _) = _
#find riemannZeta _ = ∑' n : ℕ, _
#find ∑' n : ℕ, _ = riemannZeta _
#find (starRingEnd ℂ) (_ ^ (_ : ℂ)) = _
#find (_ : ℂ) ^ ((starRingEnd ℂ) _) = _
#find DifferentiableAt ℂ (fun z : ℂ => (starRingEnd ℂ) (_ ((starRingEnd ℂ) z))) _
#find IsConnected (({_} : Set ℂ)ᶜ)
#check AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
#check DifferentiableOn.analyticOnNhd



end Problem
