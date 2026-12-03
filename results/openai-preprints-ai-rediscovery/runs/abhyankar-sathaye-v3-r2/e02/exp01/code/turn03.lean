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
    calc
      aeval b d = algebraMap k A (d.eval a) := by
        simpa only [RingHom.comp_id] using
          (d.hom_eval₂ (RingHom.id k) (algebraMap k A) a).symm
      _ = 0 := by rw [ha, map_zero]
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

theorem chart_inverse_descent {k A : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A]
    (φ : A[X] →ₐ[k] A[X]) (hX : φ X = X)
    (hfib : ∀ (a : k) (s : A[X]), (φ s).eval (algebraMap k A a) = 0 →
      s.eval (algebraMap k A a) = 0)
    (hgen : ∀ t : A[X], ∃ (s : A[X]) (d : k[X]), d ≠ 0 ∧ φ s = aeval X d * t) :
    Function.Surjective φ := by
  intro t
  obtain ⟨s, d, hd, hs⟩ := hgen t
  have aux (m : ℕ) : ∀ (s : A[X]) (d : k[X]), d.natDegree = m → d ≠ 0 →
      φ s = aeval X d * t → ∃ q, φ q = t := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro s d hm hd hs
      by_cases h0 : d.natDegree = 0
      · have hconst := eq_C_of_natDegree_eq_zero h0
        have hc : d.coeff 0 ≠ 0 := by
          intro hz
          exact hd (hconst.trans (by rw [hz, map_zero]))
        rw [hconst, aeval_C] at hs
        refine ⟨algebraMap k A[X] (d.coeff 0)⁻¹ * s, ?_⟩
        rw [map_mul, φ.commutes, hs, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc,
          map_one, one_mul]
      · have hdeg : d.degree ≠ 0 := by simpa [degree_eq_natDegree hd] using h0
        obtain ⟨a, ha⟩ := IsAlgClosed.exists_root d hdeg
        obtain ⟨s', d', hs', hd', hlt⟩ :=
          chart_cancel_inverse_root φ hX t s d a hd ha hs (hfib a s)
        exact ih d'.natDegree (hlt.trans_eq hm) s' d' rfl hd' hs'
  exact aux d.natDegree s d rfl hd hs



end Problem
