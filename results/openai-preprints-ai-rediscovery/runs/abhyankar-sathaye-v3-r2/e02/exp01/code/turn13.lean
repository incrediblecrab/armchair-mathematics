import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


open Polynomial
noncomputable section
namespace Chart

section Maps
variable {k A B D : Type*} [CommRing k] [CommRing A] [CommRing B] [CommRing D]
  [Algebra k A] [Algebra k B] [Algebra k D]

def lift (φ : A →ₐ[k] B) (x : B) : A[X] →ₐ[k] B :=
  { eval₂RingHom φ.toRingHom x with
    commutes' := fun c => by
      change eval₂ φ.toRingHom x (C (algebraMap k A c)) = _
      rw [eval₂_C]
      exact φ.commutes c }

@[simp] theorem lift_C (φ : A →ₐ[k] B) (x : B) (c : A) :
    lift φ x (C c) = φ c := by
  change eval₂ φ.toRingHom x (C c) = _
  rw [eval₂_C]
  rfl

@[simp] theorem lift_X (φ : A →ₐ[k] B) (x : B) : lift φ x X = x := eval₂_X _ _

def T2 (f g : A) : k[X][X] →ₐ[k] A := lift (aeval f) g
def T3 (f g u : A) : k[X][X][X] →ₐ[k] A := lift (T2 f g) u

theorem mapLift (ψ : B →ₐ[k] D) (φ : A →ₐ[k] B) (x : B) (p : A[X]) :
    ψ (lift φ x p) = lift (ψ.comp φ) (ψ x) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, lift_C, lift_X, AlgHom.comp_apply]

theorem map1 (φ : A →ₐ[k] B) (f : A) (p : k[X]) :
    φ (aeval f p) = aeval (φ f) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, aeval_C, aeval_X, AlgHom.commutes]

theorem map2 (φ : A →ₐ[k] B) (f g : A) (p : k[X][X]) :
    φ (T2 f g p) = T2 (φ f) (φ g) p := by
  have he : φ.comp (aeval f : k[X] →ₐ[k] A) = aeval (φ f) :=
    DFunLike.ext _ _ (fun s => map1 φ f s)
  simp only [T2, mapLift, he]

theorem map3 (φ : A →ₐ[k] B) (f g u : A) (p : k[X][X][X]) :
    φ (T3 f g u p) = T3 (φ f) (φ g) (φ u) p := by
  have he : φ.comp (T2 f g) = T2 (φ f) (φ g) :=
    DFunLike.ext _ _ (fun s => map2 φ f g s)
  simp only [T3, mapLift, he]

theorem map_shear (φ : A →ₐ[k] B) (y z l u : A) (f g t : B) (h : k[X])
    (hy : φ y = f) (hg : aeval f h + φ l * φ z = g) (hu : φ u = t)
    (p : k[X][X][X]) :
    φ (T3 y (aeval y h + l * z) u p) = T3 f g t p := by
  rw [map3, map_add, map_mul, map1, hy, hg, hu]

def spec (a : k) : A[X] →ₐ[k] A :=
  { evalRingHom (algebraMap k A a) with
    commutes' := fun c => by
      change (C (algebraMap k A c)).eval _ = _
      rw [eval_C] }

@[simp] theorem spec_C (a : k) (c : A) : spec a (C c) = c := eval_C
@[simp] theorem spec_X (a : k) : spec a (X : A[X]) = algebraMap k A a := eval_X

theorem spec3 (a : k) (f g : A[X]) (s : k[X][X][X]) :
    spec a (T3 f g X s) = T2 (spec a f) (spec a g) (spec a s) := by
  induction s using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [T3, map_mul, map_pow, lift_C, lift_X, spec_C, spec_X, map2, AlgHom.commutes]

theorem transport (f : A) (v : B) (h : k[X]) (p : k[X][X])
    (hf : ∀ q : k[X], aeval f q = 0 → q = 0)
    (hp : T2 f (aeval f h) p = 0) : T2 v (aeval v h) p = 0 := by
  have ha := map2 (aeval f : k[X] →ₐ[k] A) (X : k[X]) h p
  rw [aeval_X] at ha
  have hq := hf _ (ha.trans hp)
  have hb := map2 (aeval v : k[X] →ₐ[k] B) (X : k[X]) h p
  rw [aeval_X, hq, map_zero] at hb
  exact hb.symm
end Maps

variable {k : Type*} [Field k]
local notation "Plane" => k[X][X]
local notation "S" => k[X][X][X]

def FiberCases (f g : Plane) : Prop :=
  (∀ p : Plane, T2 f g p = 0 → p = 0) ∨
    ((∃ h : k[X], g = aeval f h) ∧ ∀ q : k[X], aeval f q = 0 → q = 0)

theorem coeff_in_chart (e : Plane ≃ₐ[k] Plane) (p : k[X]) :
    aeval (e (C (X : k[X]))) p = e (C p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, aeval_C, aeval_X]
    rw [show (C (C c) : Plane) = algebraMap k Plane c from rfl, e.commutes]

theorem pair_in_chart (e : Plane ≃ₐ[k] Plane) (w p : Plane) :
    T2 (e (C (X : k[X]))) (e w) p = e (p.comp w) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_comp, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [T2, map_mul, map_pow, mul_comp, pow_comp, X_comp, C_comp,
      lift_C, lift_X, coeff_in_chart]

theorem cases_of_chart (e : Plane ≃ₐ[k] Plane) (g : Plane) :
    FiberCases (e (C (X : k[X]))) g := by
  let w := e.symm g
  have hw : e w = g := e.apply_symm_apply _
  by_cases hw0 : w.natDegree = 0
  · right
    refine ⟨⟨w.coeff 0, ?_⟩, ?_⟩
    · rw [coeff_in_chart, ← hw]
      exact congrArg e (eq_C_of_natDegree_eq_zero hw0)
    · intro h hh
      rw [coeff_in_chart] at hh
      have hh' : C h = (0 : Plane) := e.injective (hh.trans e.map_zero.symm)
      simpa using hh'
  · left
    intro p hp
    rw [← hw, pair_in_chart] at hp
    have hc : p.comp w = 0 := e.injective (hp.trans e.map_zero.symm)
    have hz : p.natDegree = 0 := by
      have hh := congrArg natDegree hc
      rw [natDegree_comp, natDegree_zero, mul_eq_zero] at hh
      exact hh.resolve_right hw0
    have heq := eq_C_of_natDegree_eq_zero hz
    rw [heq, C_comp] at hc
    exact heq.trans hc

set_option maxHeartbeats 2000000 in
theorem prepare (f g : S) (a : k) (hdich : FiberCases (spec a f) (spec a g)) :
    ∃ (g' : S) (θ : S →ₐ[k] S),
      (∀ p, T3 f g' X (θ p) = T3 f g X p) ∧
      ∀ p, spec a (T3 f g X p) = 0 → spec a (θ p) = 0 := by
  rcases hdich with hind | ⟨⟨h, hg⟩, hf⟩
  · refine ⟨g, AlgHom.id k _, fun _ => rfl, ?_⟩
    intro p hp
    rw [spec3] at hp
    exact hind _ hp
  · let l : S := X - C (algebraMap k Plane a)
    let y : S := C (C (X : k[X]))
    let z : S := C (X : Plane)
    have hr : IsRoot (g - aeval f h) (algebraMap k Plane a) := by
      change spec a (g - aeval f h) = 0
      rw [map_sub, map1, hg, sub_self]
    obtain ⟨g', hG⟩ := dvd_iff_isRoot.mpr hr
    change g - aeval f h = l * g' at hG
    have hg' : aeval f h + l * g' = g := by rw [← hG]; ring
    let ψ : S →ₐ[k] S := T3 (k := k) f g' X
    have hy : ψ y = f := by simp only [ψ, y, T3, T2, lift_C, aeval_X]
    have hz : ψ z = g' := by simp only [ψ, z, T3, T2, lift_C, lift_X]
    have hu : ψ X = X := lift_X _ _
    have hl : ψ l = l := by
      change ψ (X - algebraMap k S a) = X - algebraMap k S a
      rw [map_sub, hu, ψ.commutes]
    have hla : spec a l = 0 := by simp only [l, map_sub, spec_X, spec_C, sub_self]
    let θ : S →ₐ[k] S := T3 (k := k) y (aeval y h + l * z) X
    refine ⟨g', θ, ?_, ?_⟩
    · exact map_shear (k := k) (A := S) (B := S) ψ y z l X f g X h hy
        (by rw [hl, hz]; exact hg') hu
    · intro p hp
      rw [spec3, hg] at hp
      change spec a (T3 y (aeval y h + l * z) X p) = 0
      rw [spec3, map_add, map_mul, map1, hla, zero_mul, add_zero]
      exact transport _ _ h _ hf hp

theorem simultaneous_descent [IsAlgClosed k] {ι : Type*} (t : ι → S) (f g : S)
    (hf : ∀ a : k, ∃ e : Plane ≃ₐ[k] Plane, e (C (X : k[X])) = spec a f)
    (d : k[X]) (hd : d ≠ 0)
    (hclear : ∀ i, ∃ p : S, T3 f g X p = aeval X d * t i) :
    ∃ g' : S, ∀ i, ∃ q : S, T3 f g' X q = t i := by
  have aux (m : ℕ) : ∀ (g : S) (d : k[X]), d.natDegree = m → d ≠ 0 →
      (∀ i, ∃ p : S, T3 f g X p = aeval X d * t i) →
      ∃ g' : S, ∀ i, ∃ q : S, T3 f g' X q = t i := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro g d hm hd hclear
      by_cases h0 : d.natDegree = 0
      · have he := eq_C_of_natDegree_eq_zero h0
        have hc : d.coeff 0 ≠ 0 := fun h => hd (he.trans (by rw [h, map_zero]))
        refine ⟨g, fun i => ?_⟩
        obtain ⟨p, hp⟩ := hclear i
        rw [he, aeval_C] at hp
        refine ⟨algebraMap k S (d.coeff 0)⁻¹ * p, ?_⟩
        rw [map_mul, AlgHom.commutes, hp, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc,
          map_one, one_mul]
      · have hdeg : d.degree ≠ 0 := by simpa [degree_eq_natDegree hd] using h0
        obtain ⟨a, ha⟩ := IsAlgClosed.exists_root d hdeg
        obtain ⟨d', hD⟩ := dvd_iff_isRoot.mpr ha
        have hn : d' ≠ 0 := fun h => hd (by rw [hD, h, mul_zero])
        have hlt : d'.natDegree < m := by
          rw [← hm, hD, natDegree_mul (X_sub_C_ne_zero a) hn, natDegree_X_sub_C]
          omega
        obtain ⟨e, he⟩ := hf a
        obtain ⟨g', θ, hcomp, hker⟩ := prepare f g a (he ▸ cases_of_chart e (spec a g))
        refine ih _ hlt g' d' rfl hn (fun i => ?_)
        obtain ⟨p, hp⟩ := hclear i
        have hzero : spec a (T3 f g X p) = 0 := by
          rw [hp, map_mul, map1, hD, map_mul, map_sub, aeval_X, aeval_C, spec_X,
            sub_self, zero_mul, zero_mul]
        obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr
          (show IsRoot (θ p) (algebraMap k Plane a) from hker p hzero)
        let ψ := T3 (k := k) f g' (X : S)
        have hu : ψ X = X := lift_X _ _
        have hc : ψ (C (algebraMap k Plane a)) = C (algebraMap k Plane a) := ψ.commutes a
        have eqn : ψ (θ p) = aeval X d * t i := (hcomp p).trans hp
        rw [hq, map_mul, map_sub, hu, hc, hD, map_mul, map_sub, aeval_X, aeval_C] at eqn
        exact ⟨q, mul_left_cancel₀ (X_sub_C_ne_zero _) (eqn.trans (mul_assoc _ _ _))⟩
  exact aux _ g d rfl hd hclear

end Chart
end



end Problem
