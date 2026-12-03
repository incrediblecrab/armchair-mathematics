import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


open Polynomial
namespace Chart

theorem poly_mem_of_vars {R D : Type*} [CommRing R] [CommRing D]
    (V : Subring D) (e : R[X] →+* D)
    (hc : ∀ c, e (C c) ∈ V) (hx : e X ∈ V) (p : R[X]) : e p ∈ V := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using V.add_mem hp hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact V.mul_mem (hc c) (V.pow_mem hx n)

theorem surj_of_hits {k : Type*} [Field k]
    (φ : k[X][X][X] →ₐ[k] k[X][X][X])
    (hy : ∃ p, φ p = C (C (X : k[X])))
    (hz : ∃ p, φ p = C (X : k[X][X]))
    (hu : φ X = X) : Function.Surjective φ := by
  let V := φ.range.toSubring
  intro p
  apply poly_mem_of_vars V (RingHom.id _) _ (show X ∈ V from ⟨X, hu⟩) p
  intro c
  apply poly_mem_of_vars V C _ (show C (X : k[X][X]) ∈ V from hz) c
  intro b
  apply poly_mem_of_vars V (C.comp C) _ (show C (C (X : k[X])) ∈ V from hy) b
  intro r
  exact φ.range.algebraMap_mem r

theorem hopfian_ring_test {R : Type*} [CommRing R] [IsNoetherianRing R]
    (φ : R →+* R) (hs : Function.Surjective φ) : Function.Injective φ := by
  exact?

#check monotone_stabilizes_iff_noetherian
#check IsNoetherian.monotone_stabilizes
#check IsNoetherianRing
#check IsNoetherian.wellFoundedGT
#check RingHom.ker_eq_bot_iff
#check RingHom.ker
#check AlgEquiv.ofBijective
#check MvPolynomial.finSuccEquiv
#check MvPolynomial.finSuccEquiv_apply
#check MvPolynomial.finSuccEquiv_X_zero
#check Polynomial.mapAlgEquiv
#check MvPolynomial.isEmptyAlgEquiv
#check AlgEquiv.restrictScalars
end Chart



end Problem
