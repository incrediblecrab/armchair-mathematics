import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


open Polynomial

noncomputable def chartPairEval {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (f g : A) : k[X][X] →+* A :=
  eval₂RingHom (aeval f : k[X] →ₐ[k] A).toRingHom g

@[simp] theorem chartPairEval_C {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (f g : A) (c : k[X]) : chartPairEval f g (C c) = aeval f c := by
  change eval₂ _ _ (C c) = _
  rw [eval₂_C]
  rfl

@[simp] theorem chartPairEval_X {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (f g : A) : chartPairEval f g (X : k[X][X]) = g := by
  change eval₂ _ _ X = _
  rw [eval₂_X]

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
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, mul_comp, pow_comp, X_comp, C_comp,
      chartPairEval_C, chartPairEval_X, chart_coeff_eval]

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
      rw [chart_coeff_eval] at hh
      have hh' : C h = (0 : k[X][X]) := e.injective (hh.trans e.map_zero.symm)
      simpa using hh'
  · left
    intro p hp
    rw [← hw, chart_pair_in_chart] at hp
    have hc : p.comp w = 0 := e.injective (hp.trans e.map_zero.symm)
    have hz : p.natDegree = 0 := by
      have hh := congrArg natDegree hc
      rw [natDegree_comp, natDegree_zero, mul_eq_zero] at hh
      exact hh.resolve_right hw0
    have heq := eq_C_of_natDegree_eq_zero hz
    rw [heq, C_comp] at hc
    exact heq.trans hc

theorem chart_map_aeval {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) (f : A) (p : k[X]) :
    φ (aeval f p) = aeval (φ f) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, aeval_C, aeval_X, AlgHom.commutes]

theorem chart_map_pair {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) (f g : A) (p : k[X][X]) :
    φ (chartPairEval f g p) = chartPairEval (φ f) (φ g) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, chartPairEval_C, chartPairEval_X, chart_map_aeval]



end Problem
