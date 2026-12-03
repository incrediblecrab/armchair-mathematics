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
  let σ : k[X][X][X] →+* k[X][X][X] := φ.toRingHom
  let e : k[X] →+* k[X][X][X] :=
    (C : k[X][X] →+* k[X][X][X]).comp (C : k[X] →+* k[X][X])
  have h0 (r : k) : ∃ q, σ q = e (C r) := ⟨algebraMap k _ r, φ.commutes r⟩
  have h1 := poly_hit (R := k) σ e h0 hy
  have h2 := poly_hit (R := k[X]) σ (C : k[X][X] →+* k[X][X][X]) h1 hz
  exact poly_hit (R := k[X][X]) σ (RingHom.id _) h2 ⟨X, hu⟩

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

theorem map_equiv_C {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (a : A) :
    mapAlgEquiv e (C a) = C (e a) := map_C _ _

theorem map_equiv_X {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) :
    mapAlgEquiv e X = X := map_X _

theorem e3_first (k : Type*) [Field k] :
    e3 k (MvPolynomial.X ((0 : Fin 1).succ.succ)) = C (C (X : k[X])) := by
  rw [e3, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_succ, map_equiv_C,
    e2, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_succ, map_equiv_C,
    e1, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero, map_equiv_X]

theorem coordinate_of_hits (F : MvPolynomial (Fin 3) ℂ)
    (φ : ℂ[X][X][X] →ₐ[ℂ] ℂ[X][X][X])
    (hf : φ (C (C (X : ℂ[X]))) = e3 ℂ F)
    (hy : ∃ p, φ p = C (C (X : ℂ[X])))
    (hz : ∃ p, φ p = C (X : ℂ[X][X]))
    (hu : φ X = X) : IsCoordinate 3 F := by
  have hs := surj_of_hits φ hy hz hu
  let v := AlgEquiv.ofBijective φ ⟨injective_of_surj_noeth φ.toRingHom hs, hs⟩
  let e := e3 ℂ
  refine ⟨(e.trans v).trans e.symm, (0 : Fin 1).succ.succ, ?_⟩
  apply e.injective
  change e (e.symm (φ (e (MvPolynomial.X ((0 : Fin 1).succ.succ))))) = e F
  rw [e.apply_symm_apply]
  exact (congrArg φ (e3_first ℂ)).trans hf

#check MvPolynomial.finSuccEquiv_X_succ
#check IsLocalization.integerNormalization_spec
#check IsLocalization.integerNormalization_map_to_map
#check Polynomial.map_injective
end Chart



end Problem
