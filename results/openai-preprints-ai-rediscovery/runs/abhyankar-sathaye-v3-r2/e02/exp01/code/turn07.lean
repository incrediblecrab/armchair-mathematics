import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


open Polynomial

noncomputable def chartIncl (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] :
    A →ₐ[k] A[X] :=
  { C with commutes' := fun _ => rfl }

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

theorem chartLift_id (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] (p : A[X]) :
    chartLift (chartIncl k A) X p = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, chartLift_C, chartLift_X]
    rfl

theorem chartVars1 {k : Type*} [CommRing k] (s : k[X]) : aeval (X : k[X]) s = s := by
  induction s using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, aeval_X, aeval_C]
    rfl

theorem chartVars2 {k : Type*} [CommRing k] (p : k[X][X]) :
    chartT2 (C (X : k[X])) X p = p := by
  have he : (aeval (C (X : k[X])) : k[X] →ₐ[k] k[X][X]) = chartIncl k k[X] := by
    apply DFunLike.ext
    intro s
    simpa only [chartVars1] using (chartMap1 (chartIncl k k[X]) (X : k[X]) s).symm
  simpa only [chartT2, he] using chartLift_id k k[X] p

theorem chartVars3 {k : Type*} [CommRing k] (p : k[X][X][X]) :
    chartT3 (C (C (X : k[X]))) (C (X : k[X][X])) X p = p := by
  have he : chartT2 (C (C (X : k[X]))) (C (X : k[X][X])) = chartIncl k k[X][X] := by
    apply DFunLike.ext
    intro s
    simpa only [chartVars2] using
      (chartMap2 (chartIncl k k[X][X]) (C (X : k[X])) (X : k[X][X]) s).symm
  simpa only [chartT3, he] using chartLift_id k k[X][X] p

noncomputable def chartSpec {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (a : k) : A[X] →ₐ[k] A :=
  { evalRingHom (algebraMap k A a) with
    commutes' := fun c => by
      change (C (algebraMap k A c)).eval _ = _
      rw [eval_C] }

theorem chartSpec3 {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (a : k) (f g : A[X]) (s : k[X][X][X]) :
    chartSpec a (chartT3 f g X s) =
      chartT2 (chartSpec a f) (chartSpec a g) (chartSpec a s) := by
  let ψ := chartT2 (chartSpec a f) (chartSpec a g)
  have he : chartSpec a s = chartT3 (C (X : k[X])) (X : k[X][X])
      (algebraMap k k[X][X] a) s := by
    calc
      chartSpec a s = chartSpec a (chartT3 (C (C (X : k[X]))) (C (X : k[X][X])) X s) :=
        congrArg (chartSpec a) (chartVars3 s).symm
      _ = _ := by
        rw [chartMap3]
        change chartT3 ((C _).eval _) ((C _).eval _) (X.eval _) s = _
        rw [eval_C, eval_C, eval_X]
  rw [he, chartMap3, chartMap3]
  simp only [chartT2, chartLift_C, chartLift_X, aeval_X, AlgHom.commutes]
  change chartT3 _ _ (X.eval _) s = _
  rw [eval_X]



end Problem
