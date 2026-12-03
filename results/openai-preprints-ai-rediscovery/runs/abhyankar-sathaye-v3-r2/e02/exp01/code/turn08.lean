import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


open Polynomial

noncomputable def chartLift {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) (x : B) : A[X] →ₐ[k] B :=
  { eval₂RingHom φ.toRingHom x with
    commutes' := fun c => by
      change eval₂ φ.toRingHom x (C (algebraMap k A c)) = _
      rw [eval₂_C]
      exact φ.commutes c }

@[simp] theorem chartLift_C {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) (x : B) (c : A) :
    chartLift φ x (C c) = φ c := by
  change eval₂ φ.toRingHom x (C c) = _
  simp only [eval₂_C, AlgHom.toRingHom_eq_coe]
  rfl

@[simp] theorem chartLift_X {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) (x : B) :
    chartLift φ x X = x := by
  change eval₂ φ.toRingHom x X = _
  exact eval₂_X _ _

noncomputable def chartT2 {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (f g : A) : k[X][X] →ₐ[k] A :=
  chartLift (aeval f) g

noncomputable def chartT3 {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (f g u : A) : k[X][X][X] →ₐ[k] A :=
  chartLift (chartT2 f g) u

theorem chartMapLift {k A B D : Type*} [CommRing k] [CommRing A] [CommRing B]
    [CommRing D] [Algebra k A] [Algebra k B] [Algebra k D]
    (ψ : B →ₐ[k] D) (φ : A →ₐ[k] B) (x : B) (p : A[X]) :
    ψ (chartLift φ x p) = chartLift (ψ.comp φ) (ψ x) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, chartLift_C, chartLift_X, AlgHom.comp_apply]

theorem chartMap1 {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) (f : A) (p : k[X]) :
    φ (aeval f p) = aeval (φ f) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, aeval_C, aeval_X, AlgHom.commutes]

theorem chartMap2 {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) (f g : A) (p : k[X][X]) :
    φ (chartT2 f g p) = chartT2 (φ f) (φ g) p := by
  have he : φ.comp (aeval f : k[X] →ₐ[k] A) = aeval (φ f) :=
    DFunLike.ext _ _ (fun s => chartMap1 φ f s)
  simp only [chartT2, chartMapLift, he]

theorem chartMap3 {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) (f g u : A) (p : k[X][X][X]) :
    φ (chartT3 f g u p) = chartT3 (φ f) (φ g) (φ u) p := by
  have he : φ.comp (chartT2 f g) = chartT2 (φ f) (φ g) :=
    DFunLike.ext _ _ (fun s => chartMap2 φ f g s)
  simp only [chartT3, chartMapLift, he]

noncomputable def chartSpec {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (a : k) : A[X] →ₐ[k] A :=
  { evalRingHom (algebraMap k A a) with
    commutes' := fun c => by
      change (C (algebraMap k A c)).eval _ = _
      rw [eval_C] }

@[simp] theorem chartSpec_C {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (a : k) (c : A) : chartSpec a (C c) = c := by
  change (C c).eval _ = c
  rw [eval_C]

@[simp] theorem chartSpec_X {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (a : k) : chartSpec a (X : A[X]) = algebraMap k A a := by
  change X.eval _ = _
  rw [eval_X]

theorem chartSpec3 {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (a : k) (f g : A[X]) (s : k[X][X][X]) :
    chartSpec a (chartT3 f g X s) =
      chartT2 (chartSpec a f) (chartSpec a g) (chartSpec a s) := by
  induction s using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [chartT3, map_mul, map_pow, chartLift_C, chartLift_X, chartSpec_C,
      chartSpec_X, chartMap2, AlgHom.commutes]

theorem chart_relation_transport {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A) (v : B) (h : k[X]) (p : k[X][X])
    (hf : ∀ q : k[X], aeval f q = 0 → q = 0)
    (hp : chartT2 f (aeval f h) p = 0) : chartT2 v (aeval v h) p = 0 := by
  have ha := chartMap2 (aeval f : k[X] →ₐ[k] A) (X : k[X]) h p
  rw [aeval_X] at ha
  have hq := hf _ (ha.trans hp)
  have hb := chartMap2 (aeval v : k[X] →ₐ[k] B) (X : k[X]) h p
  rw [aeval_X, hq, map_zero] at hb
  exact hb.symm



end Problem
