import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


-- from e03/library/l00
namespace Problem

open MvPolynomial

theorem lowDegree_unit_residue {n : ℕ} {F G : MvPolynomial (Fin n) ℂ}
    (hF : QuotientIsPolynomialRing n F) (hdeg : G.totalDegree < F.totalDegree)
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span {F}) G)) :
    ∃ a : ℂ, IsUnit a ∧ G = C a := by
  obtain ⟨e⟩ := hF
  let ψ := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have hu' : IsUnit (ψ G) := hu.map e.toAlgHom
  obtain ⟨ha, hd⟩ := isUnit_iff_totalDegree_of_isReduced.mp hu'
  obtain ⟨a, ha, he⟩ : ∃ a : ℂ, IsUnit a ∧ ψ G = C a :=
    ⟨_, ha, totalDegree_eq_zero_iff_eq_C.mp hd⟩
  refine ⟨a, ha, ?_⟩
  have hres : Ideal.Quotient.mk (Ideal.span {F}) G =
      Ideal.Quotient.mk (Ideal.span {F}) (C a) :=
    e.injective (he.trans (ψ.commutes a).symm)
  obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hres)
  by_contra hne
  have hs := sub_ne_zero.mpr hne
  have hf : F ≠ 0 := fun h => hs (by rw [hQ, h, zero_mul])
  have hq : Q ≠ 0 := fun h => hs (by rw [hQ, h, mul_zero])
  have hle := totalDegree_sub G (C a)
  rw [hQ, totalDegree_mul_of_isDomain hf hq, totalDegree_C] at hle
  omega

theorem quotientPolynomial_totalDegree_pos {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin n) ℂ} (hF : QuotientIsPolynomialRing n F) :
    0 < F.totalDegree := by
  obtain ⟨e⟩ := hF
  by_contra h
  obtain ⟨a, ha⟩ : ∃ a : ℂ, F = C a :=
    ⟨_, totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos h)⟩
  by_cases hc : a = 0
  · have hzero : F = 0 := ha.trans (by rw [hc, map_zero])
    have hI : Ideal.span {F} = ⊥ := by rw [hzero, Ideal.span_singleton_zero]
    let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
    have hbij : Function.Bijective q := by
      refine ⟨?_, Ideal.Quotient.mk_surjective⟩
      intro x y hxy
      have hm : x - y ∈ Ideal.span {F} := Ideal.Quotient.eq.mp hxy
      rw [hI, Ideal.mem_bot] at hm
      exact sub_eq_zero.mp hm
    have hdim := ((AlgEquiv.ofBijective q hbij).trans e).trdeg_eq
    have dim (m : ℕ) : Algebra.trdeg ℂ (MvPolynomial (Fin m) ℂ) = (m : Cardinal) := by
      simpa only [Cardinal.mk_fin] using
        (IsTranscendenceBasis.mvPolynomial (Fin m) ℂ).cardinalMk_eq_trdeg.symm
    rw [dim n, dim (n - 1)] at hdim
    have he : n = n - 1 := by exact_mod_cast hdim
    omega
  · have hu : IsUnit F := ha.symm ▸ (isUnit_iff_ne_zero.mpr hc).map (C (σ := Fin n))
    have hp := (Ideal.Quotient.isDomain_iff_prime (Ideal.span {F})).mp
      (Function.Injective.isDomain e e.injective)
    exact hp.ne_top (Ideal.span_singleton_eq_top.mpr hu)

theorem allFibers_irreducible {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin n) ℂ}
    (hF : QuotientIsPolynomialRing n F) (c : ℂ) : Irreducible (F - C c) := by
  have hpos := quotientPolynomial_totalDegree_pos hn hF
  have hd : (F - C c).totalDegree = F.totalDegree := by
    have upper := totalDegree_sub F (C c)
    have lower := totalDegree_add (F - C c) (C c)
    have cancel : F - C c + C c = F := sub_add_cancel F (C c)
    rw [cancel] at lower
    simp only [totalDegree_C, Nat.max_zero] at upper lower
    exact Nat.le_antisymm upper lower
  have hpos' : 0 < (F - C c).totalDegree := hd.symm ▸ hpos
  have hne : F - C c ≠ 0 := by
    intro h
    simp [h] at hpos'
  by_cases hc : c = 0
  · subst c
    simp only [map_zero, sub_zero] at hne ⊢
    obtain ⟨e⟩ := hF
    have hp := (Ideal.Quotient.isDomain_iff_prime (Ideal.span {F})).mp
      (Function.Injective.isDomain e e.injective)
    exact ((Ideal.span_singleton_prime hne).mp hp).irreducible
  refine irreducible_iff.mpr ⟨fun hu =>
    (Nat.ne_of_gt hpos') (isUnit_iff_totalDegree_of_isReduced.mp hu).2, ?_⟩
  intro G H hGH
  have hG : G ≠ 0 := fun h => hne (by rw [hGH, h, zero_mul])
  have hH : H ≠ 0 := fun h => hne (by rw [hGH, h, mul_zero])
  have hsum := congrArg MvPolynomial.totalDegree hGH
  rw [totalDegree_mul_of_isDomain hG hH] at hsum
  let q := Ideal.Quotient.mk (Ideal.span {F})
  have hqF : q F = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hu : IsUnit (q G * q H) := by
    rw [← map_mul, ← hGH, map_sub, hqF, zero_sub]
    exact ((isUnit_iff_ne_zero.mpr hc).map (q.comp C)).neg
  have hsmall : G.totalDegree < F.totalDegree ∨ H.totalDegree < F.totalDegree := by
    omega
  rcases hsmall with hg | hh
  · obtain ⟨a, ha, rfl⟩ := lowDegree_unit_residue hF hg (isUnit_of_mul_isUnit_left hu)
    exact Or.inl (ha.map C)
  · obtain ⟨a, ha, rfl⟩ := lowDegree_unit_residue hF hh (isUnit_of_mul_isUnit_right hu)
    exact Or.inr (ha.map C)

end Problem

open MvPolynomial
open scoped BigOperators

structure FiberChart {R σ τ : Type*} [CommRing R] (F : MvPolynomial σ R) where
  a : σ → MvPolynomial τ R
  b : τ → MvPolynomial σ R
  H : σ → MvPolynomial σ R
  vanish : bind₁ a F = 0
  leftInv : ∀ j, bind₁ a (b j) = X j
  rightMod : ∀ i, X i - bind₁ b (a i) = F * H i

noncomputable def FiberChart.baseChange {R S σ τ : Type*} [CommRing R] [CommRing S]
    {F : MvPolynomial σ R} (c : FiberChart (τ := τ) F) (f : R →+* S) :
    FiberChart (τ := τ) (map f F) where
  a i := map f (c.a i)
  b j := map f (c.b j)
  H i := map f (c.H i)
  vanish := by simpa only [← map_bind₁, c.vanish, map_zero]
  leftInv j := by rw [← map_bind₁, c.leftInv, map_X]
  rightMod i := by
    simpa only [map_sub, map_X, map_bind₁, map_mul] using congrArg (map f) (c.rightMod i)

noncomputable def FiberChart.coeffSet {R σ τ : Type*} [CommRing R] [Fintype σ] [Fintype τ]
    {F : MvPolynomial σ R} (c : FiberChart (τ := τ) F) : Finset R := by
  classical
  exact F.coeffs ∪ ((Finset.univ.biUnion fun i => (c.a i).coeffs) ∪
    ((Finset.univ.biUnion fun j => (c.b j).coeffs) ∪
     (Finset.univ.biUnion fun i => (c.H i).coeffs)))

theorem FiberChart.descend {R σ τ : Type*} [CommRing R] [Fintype σ] [Fintype τ]
    {F : MvPolynomial σ R} (c : FiberChart (τ := τ) F) (A : Subalgebra ℤ R)
    (hA : ∀ x ∈ c.coeffSet, x ∈ A) :
    ∃ F' : MvPolynomial σ A, map A.val F' = F ∧ Nonempty (FiberChart (τ := τ) F') := by
  classical
  have liftP {ι : Type*} (P : MvPolynomial ι R) (hP : P.coeffs ⊆ c.coeffSet) :
      ∃ P' : MvPolynomial ι A, map A.val P' = P := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro x hx
    exact ⟨⟨x, hA x (hP hx)⟩, rfl⟩
  obtain ⟨F', hF'⟩ := liftP F (by intro x hx; simp [coeffSet, hx])
  have la (i : σ) := liftP (c.a i) (by
    intro x hx
    simp only [coeffSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inr (Or.inl ⟨i, hx⟩))
  have lb (j : τ) := liftP (c.b j) (by
    intro x hx
    simp only [coeffSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inl ⟨j, hx⟩)))
  have lH (i : σ) := liftP (c.H i) (by
    intro x hx
    simp only [coeffSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr ⟨i, hx⟩)))
  choose a ha using la
  choose b hb using lb
  choose H hH using lH
  have inj (ι : Type*) : Function.Injective (map (σ := ι) A.val) :=
    map_injective _ Subtype.val_injective
  refine ⟨F', hF', ⟨⟨a, b, H, inj τ ?_, fun j => inj τ ?_, fun i => inj σ ?_⟩⟩⟩
  · simpa only [map_bind₁, ha, hF', map_zero] using c.vanish
  · simpa only [map_bind₁, ha, hb, map_X] using c.leftInv j
  · simpa only [map_sub, map_X, map_bind₁, ha, hb, map_mul, hF', hH] using c.rightMod i

theorem scalar_eval_of_degree_dvd {R σ : Type*} [CommRing R] [Fintype σ]
    (F : MvPolynomial σ R) {p : ℕ} (hdeg : ∀ d ∈ F.support, p ∣ ∑ i, d i)
    {z : R} (hz : z ^ p = 1) (v : σ → R) :
    aeval (fun i => z * v i) F = aeval v F := by
  classical
  simp only [aeval_eq_eval, eval_eq']
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨k, hk⟩ := hdeg d hd
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk, pow_mul, hz,
    one_pow, one_mul]

#check MvPolynomial.support_map_subset
#check MvPolynomial.support_map_of_injective
#check MvPolynomial.coeff_map
#check MvPolynomial.mem_support_iff
#check Equiv.subtypeEquivRight



end Problem
