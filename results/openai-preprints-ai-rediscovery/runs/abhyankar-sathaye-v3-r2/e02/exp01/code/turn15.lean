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

theorem poly_hit {A R D : Type*} [CommRing A] [CommRing R] [CommRing D]
    (φ : A →+* D) (e : R[X] →+* D)
    (hc : ∀ c, ∃ q, φ q = e (C c)) (hx : ∃ q, φ q = e X)
    (p : R[X]) : ∃ q, φ q = e p := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hr
    exact ⟨s + t, by rw [map_add, map_add, hs, ht]⟩
  | monomial n c =>
    obtain ⟨s, hs⟩ := hc c
    obtain ⟨t, ht⟩ := hx
    exact ⟨s * t ^ n, by rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow,
      map_pow, hs, ht]⟩

theorem surj_of_hits {k : Type*} [Field k]
    (φ : k[X][X][X] →ₐ[k] k[X][X][X])
    (hy : ∃ p, φ p = C (C (X : k[X])))
    (hz : ∃ p, φ p = C (X : k[X][X]))
    (hu : φ X = X) : Function.Surjective φ := by
  let σ := φ.toRingHom
  have h0 (r : k) : ∃ q, σ q = C (C (C r)) := ⟨algebraMap k _ r, φ.commutes r⟩
  have h1 (p : k[X]) : ∃ q, σ q = C (C p) := poly_hit σ (C.comp C) h0 hy p
  have h2 (p : k[X][X]) : ∃ q, σ q = C p := poly_hit σ C h1 hz p
  exact fun p => poly_hit σ (RingHom.id _) h2 ⟨X, hu⟩ p

theorem injective_of_surj_noeth {R : Type*} [CommRing R] [IsNoetherianRing R]
    (φ : R →+* R) (hs : Function.Surjective φ) : Function.Injective φ := by
  let E : ℕ → R →+* R := Nat.rec (RingHom.id R) (fun _ f => φ.comp f)
  have inc (n : ℕ) : RingHom.ker (E n) ≤ RingHom.ker (E (n + 1)) := by
    intro x hx
    change E n x = 0 at hx
    change φ (E n x) = 0
    rw [hx, map_zero]
  let K : ℕ →o Submodule R R :=
    ⟨fun n => RingHom.ker (E n), monotone_nat_of_le_succ inc⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) K
  have sur (m : ℕ) : Function.Surjective (E m) := by
    induction m with
    | zero => exact fun x => ⟨x, rfl⟩
    | succ m ih => exact hs.comp ih
  intro x y hxy
  obtain ⟨w, hw⟩ := sur n (x - y)
  have hw' : w ∈ K (n + 1) := by
    change φ (E n w) = 0
    rw [hw, map_sub, hxy, sub_self]
  rw [← hn _ (Nat.le_succ n)] at hw'
  exact sub_eq_zero.mp (hw.symm.trans (show E n w = 0 from hw'))

noncomputable def e1 (k : Type*) [Field k] :
    MvPolynomial (Fin 1) k ≃ₐ[k] k[X] :=
  (MvPolynomial.finSuccEquiv k 0).trans
    (mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv k (Fin 0)))

noncomputable def e2 (k : Type*) [Field k] :
    MvPolynomial (Fin 2) k ≃ₐ[k] k[X][X] :=
  (MvPolynomial.finSuccEquiv k 1).trans (mapAlgEquiv (e1 k))

noncomputable def e3 (k : Type*) [Field k] :
    MvPolynomial (Fin 3) k ≃ₐ[k] k[X][X][X] :=
  (MvPolynomial.finSuccEquiv k 2).trans (mapAlgEquiv (e2 k))

theorem e3_first (k : Type*) [Field k] :
    e3 k (MvPolynomial.X ((0 : Fin 1).succ.succ)) = C (C (X : k[X])) := by
  simp [e3, e2, e1, MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.finSuccEquiv_X_zero,
    mapAlgEquiv_apply]

#check Polynomial.mapAlgEquiv_apply
#check IsFractionRing.div_surjective
#check IsLocalization.surj
#check IsLocalization.exist_integer_multiples
#check Polynomial.exists_integer_normalization
#check IsLocalization.integerNormalization
#check Polynomial.induction_on'
#check Submonoid.LocalizationMap
end Chart



end Problem
