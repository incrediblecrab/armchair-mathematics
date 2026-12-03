import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


open Polynomial

theorem chart_eval_aeval {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (F : A[X]) (h : k[X]) (x : A) :
    (aeval F h).eval x = aeval (F.eval x) h := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, eval_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, aeval_C, aeval_X, eval_mul, eval_pow,
      show algebraMap k A[X] c = C (algebraMap k A c) from rfl, eval_C]

theorem chart_cancel_denominator_root {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (F H : A[X]) (d h : k[X]) (a : k) (hd : d ≠ 0) (ha : d.eval a = 0)
    (hchart : H.eval (algebraMap k A a) = aeval (F.eval (algebraMap k A a)) h) :
    ∃ (H' : A[X]) (d' : k[X]),
      H - aeval F h = (X - C (algebraMap k A a)) * H' ∧
      d = (X - C a) * d' ∧ d' ≠ 0 ∧ d'.natDegree < d.natDegree := by
  have hroot : IsRoot (H - aeval F h) (algebraMap k A a) := by
    change (H - aeval F h).eval (algebraMap k A a) = 0
    rw [eval_sub, chart_eval_aeval, hchart, sub_self]
  obtain ⟨H', hH'⟩ := dvd_iff_isRoot.mpr hroot
  have hdroot : IsRoot d a := ha
  obtain ⟨d', hd'⟩ := dvd_iff_isRoot.mpr hdroot
  have hn : d' ≠ 0 := by
    intro hz
    exact hd (by rw [hd', hz, mul_zero])
  refine ⟨H', d', hH', hd', hn, ?_⟩
  rw [hd', natDegree_mul (X_sub_C_ne_zero a) hn, natDegree_X_sub_C]
  omega



end Problem
