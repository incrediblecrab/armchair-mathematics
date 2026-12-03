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

section PencilCriterion

variable {R : Type*} [CommRing R] [IsDomain R]

theorem pencil_irred_const {F : R} (hF : Irreducible F) :
    Irreducible (Polynomial.C F) := by
  first
  | exact?
  | refine irreducible_iff.mpr ⟨?_, ?_⟩
    · intro hu
      exact hF.not_isUnit (by simpa using hu.map (Polynomial.evalRingHom (0 : R)))
    · intro p q hpq
      have hn : Polynomial.C F ≠ 0 := by simpa using hF.ne_zero
      have hp : p ≠ 0 := fun h => hn (by rw [hpq, h, zero_mul])
      have hq : q ≠ 0 := fun h => hn (by rw [hpq, h, mul_zero])
      have hd := congrArg Polynomial.natDegree hpq
      rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hp hq] at hd
      have ep := Polynomial.eq_C_of_natDegree_eq_zero (p := p) (by omega)
      have eq := Polynomial.eq_C_of_natDegree_eq_zero (p := q) (by omega)
      rw [ep, eq, ← map_mul] at hpq
      rcases hF.isUnit_or_isUnit (Polynomial.C_injective hpq) with h | h
      · exact Or.inl (ep ▸ h.map Polynomial.C)
      · exact Or.inr (eq ▸ h.map Polynomial.C)

theorem pencil_graph_forces_translation {F : R} (hF : Irreducible F)
    (σ : Polynomial R ≃+* Polynomial R)
    (hzero : Polynomial.eval 0 (σ (Polynomial.C F)) = F)
    (hgraph : Polynomial.eval F (σ (Polynomial.C F)) = 0) :
    σ (Polynomial.C F) = Polynomial.C F - Polynomial.X := by
  have hi := (MulEquiv.irreducible_iff σ).mpr (pencil_irred_const hF)
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hgraph
  have hu := (hi.isUnit_or_isUnit hq).resolve_left (Polynomial.not_isUnit_X_sub_C F)
  obtain ⟨a, _, rfl⟩ := Polynomial.isUnit_iff.mp hu
  have he := congrArg (Polynomial.eval 0) hq
  simp only [hzero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, zero_sub] at he
  have hc : F * (1 + a) = 0 := by linear_combination he
  have ha : a = -1 := by
    have h := (mul_eq_zero.mp hc).resolve_left hF.ne_zero
    linear_combination h
  rw [hq, ha, map_neg, map_one]
  ring

end PencilCriterion

#check Polynomial.ringHom_ext
#check Polynomial.ringHom_ext'
#check Polynomial.algHom_ext
#check Polynomial.CAlgHom
#check Polynomial.evalAlgHom
#check Polynomial.mapAlgHom
#check Polynomial.map_surjective
#check Polynomial.map_eq_zero_iff
#check Polynomial.coeff_map
#check Polynomial.ext_iff
#check Polynomial.eval₂_C
#check Polynomial.eval₂_X
#check Polynomial.algEquivOfAlgEquiv
#check Polynomial.mapEquiv
#check MvPolynomial.finSuccEquiv_X_zero
#check MvPolynomial.finSuccEquiv_X_succ
#check RingEquiv.toAlgEquiv
#check AlgEquiv.ofRingEquiv
#check Ideal.Quotient.lift_mk
#check Ideal.Quotient.lift_mkₐ



end Problem
