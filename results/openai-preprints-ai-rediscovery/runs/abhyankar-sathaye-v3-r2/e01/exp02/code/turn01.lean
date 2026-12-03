import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


open Polynomial in
theorem quadratic_presentation_rank_obstruction (a b c d e f : ℂ) :
    ∃ u v s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧
      (2*u + a)*s + b*t = 0 ∧
      (v + c)*s + (u + d)*t = 0 ∧
      e*s + (2*v + f)*t = 0 := by
  -- With independent quadratic parts, a linear target change makes p's
  -- quadratic parts (u², uv, v²). This finds a kernel vector of its Jacobian.
  by_cases he : e = 0
  · subst e
    exact ⟨-a/2, -c, 1, 0, Or.inl one_ne_zero, by ring, by ring, by ring⟩
  let R : ℂ[X] := C e * X^3 + C (f - 2*c) * X^2 + C (a - 2*d) * X + C b
  have hc : R.coeff 3 = e := by
    norm_num [R, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  have h3 : 3 ≤ R.natDegree :=
    le_natDegree_of_ne_zero (show R.coeff 3 ≠ 0 by rwa [hc])
  have hn : R.natDegree ≠ 0 := by omega
  have hR : R ≠ 0 := fun hz => he (by simpa [hz] using hc.symm)
  have hd : R.degree ≠ 0 := by
    rw [degree_eq_natDegree hR]
    exact_mod_cast hn
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root R (by first | exact hd | exact hn | omega)
  have h : e*s^3 + (f - 2*c)*s^2 + (a - 2*d)*s + b = 0 := by
    simpa [Polynomial.IsRoot, R] using hs
  let v := -(e*s + f)/2
  refine ⟨-(v + c)*s - d, v, s, 1, Or.inr one_ne_zero, ?_, by ring, ?_⟩
  · dsimp [v]
    linear_combination h
  · dsimp [v]
    ring



end Problem
