import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


open Polynomial

theorem chart_cancel_inverse_root {k A : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] (φ : A[X] →ₐ[k] A[X]) (hX : φ X = X)
    (t s : A[X]) (d : k[X]) (a : k) (hd : d ≠ 0) (ha : d.eval a = 0)
    (hs : φ s = aeval (X : A[X]) d * t)
    (hinj : (φ s).eval (algebraMap k A a) = 0 → s.eval (algebraMap k A a) = 0) :
    ∃ (s' : A[X]) (d' : k[X]), φ s' = aeval (X : A[X]) d' * t ∧
      d' ≠ 0 ∧ d'.natDegree < d.natDegree := by
  let b := algebraMap k A a
  have hc : φ (C b) = C b := φ.commutes a
  have he : aeval b d = 0 := by
    change eval₂ (algebraMap k A) (algebraMap k A a) d = 0
    rw [← hom_eval₂, ha, map_zero]
  have hroot : IsRoot s b := by
    apply hinj
    rw [hs, eval_mul, chart_eval_aeval, eval_X, he, zero_mul]
  obtain ⟨s', hS⟩ := dvd_iff_isRoot.mpr hroot
  obtain ⟨d', hD⟩ := dvd_iff_isRoot.mpr (show IsRoot d a from ha)
  have hn : d' ≠ 0 := by
    intro hz
    exact hd (by rw [hD, hz, mul_zero])
  refine ⟨s', d', ?_, hn, ?_⟩
  · rw [hS, map_mul, map_sub, hX, hc, hD, map_mul, map_sub, aeval_X, aeval_C] at hs
    exact mul_left_cancel₀ (X_sub_C_ne_zero b) (hs.trans (mul_assoc _ _ _))
  · rw [hD, natDegree_mul (X_sub_C_ne_zero a) hn, natDegree_X_sub_C]
    omega

#check IsAlgClosed.exists_root
#check Polynomial.eq_C_of_natDegree_eq_zero
#check Polynomial.hom_eval₂
#check MvPolynomial.pderiv
#check MvPolynomial.pderiv_bind₁
#check Polynomial.derivative_eq_zero
#check Polynomial.aeval_injective_of_transcendental



end Problem
