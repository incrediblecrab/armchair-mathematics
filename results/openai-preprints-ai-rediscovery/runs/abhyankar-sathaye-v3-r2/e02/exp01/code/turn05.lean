import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


open Polynomial

def chartPairEval {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (f g : A) : k[X][X] →+* A :=
  eval₂RingHom (aeval f : k[X] →ₐ[k] A).toRingHom g

theorem chart_coeff_eval {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (e : k[X][X] ≃ₐ[k] A) (p : k[X]) :
    aeval (e (C (X : k[X]))) p = e (C p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, aeval_C, aeval_X]
    rw [show (C (C c) : k[X][X]) = algebraMap k k[X][X] c from rfl, e.commutes]

theorem chart_pair_in_chart {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (e : k[X][X] ≃ₐ[k] A) (w p : k[X][X]) :
    chartPairEval (e (C (X : k[X]))) (e w) p = e (p.comp w) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_comp, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_comp, pow_comp, X_comp, C_comp,
      map_mul, map_pow]
    change aeval (e (C (X : k[X]))) c * e w ^ n = e (C c) * e w ^ n
    rw [chart_coeff_eval]

theorem chart_fiber_dichotomy {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (f g : A) (e : k[X][X] ≃ₐ[k] A) (he : e (C (X : k[X])) = f) :
    (∀ p : k[X][X], chartPairEval f g p = 0 → p = 0) ∨
    ((∃ h : k[X], g = aeval f h) ∧ ∀ h : k[X], aeval f h = 0 → h = 0) := by
  subst f
  let w := e.symm g
  have hw : e w = g := e.apply_symm_apply _
  by_cases hw0 : w.natDegree = 0
  · right
    refine ⟨⟨w.coeff 0, ?_⟩, ?_⟩
    · rw [chart_coeff_eval, ← hw]
      exact congrArg e (eq_C_of_natDegree_eq_zero hw0)
    · intro h hh
      rw [chart_coeff_eval, ← e.map_zero] at hh
      exact C_injective (e.injective hh)
  · left
    intro p hp
    rw [← hw, chart_pair_in_chart, ← e.map_zero] at hp
    have hc := e.injective hp
    have hz : p.natDegree = 0 := by
      have hh := congrArg natDegree hc
      rw [natDegree_comp, natDegree_zero, mul_eq_zero] at hh
      exact hh.resolve_right hw0
    have heq := eq_C_of_natDegree_eq_zero hz
    rw [heq, C_comp] at hc
    exact heq.trans hc



end Problem
