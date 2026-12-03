import Mathlib

open scoped BigOperators

namespace Problem

abbrev Cube (ι : Type*) := ι → Bool

def sign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

noncomputable def character {ι : Type*} (s : Finset ι) (x : Cube ι) : ℝ :=
  ∏ i ∈ s, sign (x i)

noncomputable def fourierCoeff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) : ℝ := by
  classical
  exact average (fun x => f x * character s x)

noncomputable def fourierDegree {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Finset ι => fourierCoeff f s ≠ 0)).sup Finset.card

def IsBoolean {α : Type*} (f : α → ℝ) : Prop :=
  ∀ x, f x = -1 ∨ f x = 1

noncomputable def singletonSum {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℝ :=
  ∑ i, fourierCoeff f {i}

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ C * Real.sqrt (fourierDegree f)


open Polynomial
open scoped Polynomial

theorem reflected_quartic_layer_relation (p : ℝ[X]) (hd : p.natDegree ≤ 4)
    (hs : ∀ t : ℝ, p.eval (12 - t) = p.eval t) :
    55 * p.eval 3 - 132 * p.eval 2 + 105 * p.eval 1 - 28 * p.eval 0 = 0 := by
  have hexp : p = C (p.coeff 0) + C (p.coeff 1) * X +
      C (p.coeff 2) * X ^ 2 + C (p.coeff 3) * X ^ 3 +
      C (p.coeff 4) * X ^ 4 := by
    ext i
    by_cases hi : i ≤ 4
    · interval_cases i <;> simp [coeff_C, coeff_X, coeff_X_pow]
    · have hz : p.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hn (j : ℕ) (hj : j ≤ 4) : j ≠ i := by omega
      simp [hz, coeff_C, coeff_X, coeff_X_pow,
        hn 0 (by decide), hn 1 (by decide), hn 2 (by decide),
        hn 3 (by decide), hn 4 (by decide),
        Ne.symm (hn 0 (by decide)), Ne.symm (hn 1 (by decide)),
        Ne.symm (hn 2 (by decide)), Ne.symm (hn 3 (by decide)),
        Ne.symm (hn 4 (by decide))]
  have hv (t : ℝ) : p.eval t = p.coeff 0 + p.coeff 1 * t +
      p.coeff 2 * t ^ 2 + p.coeff 3 * t ^ 3 + p.coeff 4 * t ^ 4 := by
    conv_lhs => rw [hexp]
    simp
  have h0 := hs 0
  have h1 := hs 1
  simp only [hv] at h0 h1 ⊢
  norm_num at h0 h1 ⊢
  linarith

theorem blocks3334_pair_obstruction
    (aa ab ac ad bb bc bd cc cd dd : ℕ)
    (haa : aa ≤ 1)
    (ht : aa + bb + cc + 2 * dd + 3 * (ab + ac + bc) + 4 * (ad + bd + cd) = 4)
    (ha : 4 ≤ 2 * aa + 3 * (ab + ac) + 4 * ad)
    (hb : 0 < bb + ab + bc + bd)
    (hd : 0 < dd + ad + bd + cd) : False := by
  by_cases h : ad = 0
  · have h₁ : 0 < ab + ac := by omega
    have h₂ : bd + cd = 0 := by omega
    omega
  · omega



end Problem
