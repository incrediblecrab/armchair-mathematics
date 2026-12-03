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

open scoped Polynomial

private abbrev LinePlane := (ℂ[X])[X]

private theorem degree_zero_of_dvd_base {g : LinePlane} {r : ℂ[X]}
    (hr : r ≠ 0) (hd : g ∣ Polynomial.C r) : g.natDegree = 0 := by
  have hr' : Polynomial.C r ≠ (0 : LinePlane) := by simpa using hr
  simpa using Polynomial.natDegree_le_of_dvd hd hr'

private theorem parallel_factor_degree (g : LinePlane)
    (h : g ∣ Polynomial.C (Polynomial.X : ℂ[X]) ∨
      IsCoprime (Polynomial.C (Polynomial.X : ℂ[X])) g ∧
        Nonempty ((LinePlane ⧸ Ideal.span {g}) ≃ₐ[ℂ] ℂ[X])) :
    g.natDegree = 0 := by
  rcases h with hd | ⟨⟨a, b, hab⟩, ⟨e⟩⟩
  · exact degree_zero_of_dvd_base Polynomial.X_ne_zero hd
  let u : LinePlane := Polynomial.C Polynomial.X
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {g})
  let ψ := e.toAlgHom.comp q
  have hq : q g = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hg : ψ g = 0 := by
    change e (q g) = 0
    rw [hq, map_zero]
  change a * u + b * g = 1 at hab
  have he := congrArg ψ hab
  rw [map_add, map_mul, map_mul, hg, mul_zero, add_zero, map_one] at he
  have hu : IsUnit (ψ a * ψ u) := he.symm ▸ isUnit_one
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp (isUnit_of_mul_isUnit_right hu)
  have hconst : ψ (Polynomial.C (Polynomial.C c)) = Polynomial.C c := ψ.commutes c
  have hres : q u = q (Polynomial.C (Polynomial.C c)) :=
    e.injective (hc.symm.trans hconst.symm)
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hres)
  change g ∣ Polynomial.C (Polynomial.X : ℂ[X]) - Polynomial.C (Polynomial.C c) at hd
  rw [← map_sub] at hd
  exact degree_zero_of_dvd_base (Polynomial.X_sub_C_ne_zero c) hd

#check WfDvdMonoid.induction_on_irreducible
#check UniqueFactorizationMonoid.induction_on_prime
#check Polynomial.natDegree_mul_le
#check dvd_mul_left
#check dvd_mul_right

theorem straighten_disjoint_line_factors (A : (ℂ[X])[X])
    (h : ∀ g : (ℂ[X])[X], Irreducible g → g ∣ A →
      g ∣ Polynomial.C (Polynomial.X : ℂ[X]) ∨
        IsCoprime (Polynomial.C (Polynomial.X : ℂ[X])) g ∧
          Nonempty ((((ℂ[X])[X]) ⧸ Ideal.span {g}) ≃ₐ[ℂ] ℂ[X])) :
    ∃ k : ℂ[X], A = Polynomial.C k := by
  suffices H : ∀ s : LinePlane, s ∣ A → s.natDegree = 0 from
    ⟨_, Polynomial.eq_C_of_natDegree_eq_zero (H A dvd_rfl)⟩
  intro s
  induction s using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit s hs =>
    obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp hs
    rw [← hr]
    simp
  | mul s i hs hi ih =>
    intro hd
    have hi0 := parallel_factor_degree i (h i hi ((dvd_mul_left _ _).trans hd))
    have hs0 := ih ((dvd_mul_right _ _).trans hd)
    have hle := Polynomial.natDegree_mul_le (p := s) (q := i)
    omega



end Problem
