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

#find analyticOrderAt _ _ = 1
#find analyticOrderAt _ _ = 1 ↔ _
#find analyticOrderAt _ _ = ((_ : ℕ) : ℕ∞) ↔ _
#find _ ↔ analyticOrderAt _ _ = ((_ : ℕ) : ℕ∞)
#find analyticOrderAt (deriv _) _ = _
#find AnalyticAt ℂ (dslope _ _) _
#find AnalyticAt ℂ riemannZeta _
#find DifferentiableOn ℂ riemannZeta _
#check differentiableAt_riemannZeta
#check DifferentiableOn.analyticAt
#check dslope_same
#check sub_smul_dslope
#check finsum_of_infinite_support
#check finsum_mem_def
#find (∑ᶠ i ∈ _, _) = ∑ᶠ i, _

theorem moment_count_linear_bound {a b n s x q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hn : 0 ≤ n) (hs : 0 ≤ s) (hfirst : a * n ≤ x)
    (hsecond : q ≤ b * n) (hcs : x ^ 2 ≤ s * q) :
    a ^ 2 / b * n ≤ s := by
  rcases hn.eq_or_lt with rfl | hn'
  · simpa using hs
  have hh : (a * n) ^ 2 ≤ s * (b * n) :=
    (pow_le_pow_left₀ (mul_nonneg ha.le hn) hfirst 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hsecond hs))
  have hh' : (a ^ 2 * n) * n ≤ (s * b) * n := by
    nlinarith only [hh]
  rw [div_mul_eq_mul_div, div_le_iff₀ hb]
  exact le_of_mul_le_mul_right hh' hn'

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)


#check @answer
#print axioms answer

end Problem
