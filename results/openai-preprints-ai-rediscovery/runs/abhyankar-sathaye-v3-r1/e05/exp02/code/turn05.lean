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

private def SubstMod {R : Type*} [CommRing R] (p : R[X]) (k : R) : Prop :=
  (∀ q : R[X], ∃ d : R[X], Polynomial.C k ∣ q - d.comp p) ∧
  (∀ q : R[X], Polynomial.C k ∣ q.comp p → Polynomial.C k ∣ q)

private theorem substMod_mul {R : Type*} [CommRing R] [IsDomain R]
    (p : R[X]) {l m : R} (hl : l ≠ 0)
    (sl : SubstMod p l) (sm : SubstMod p m) : SubstMod p (l * m) := by
  constructor
  · intro q
    obtain ⟨d, t, ht⟩ := sl.1 q
    obtain ⟨b, u, hu⟩ := sm.1 t
    refine ⟨d + Polynomial.C l * b, u, ?_⟩
    rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, map_mul]
    linear_combination ht + Polynomial.C l * hu
  · intro q h
    rw [map_mul] at h
    obtain ⟨t, ht⟩ := sl.2 q ((dvd_mul_right _ _).trans h)
    obtain ⟨u, hu⟩ := h
    rw [ht, Polynomial.mul_comp, Polynomial.C_comp, mul_assoc] at hu
    have hc : Polynomial.C l ≠ 0 := by simpa using hl
    obtain ⟨b, hb⟩ := sm.2 t ⟨u, mul_left_cancel₀ hc hu⟩
    exact ⟨b, by rw [ht, hb, map_mul, mul_assoc]⟩

private theorem substMod_unit {R : Type*} [CommRing R] (p : R[X]) {k : R}
    (hk : IsUnit k) : SubstMod p k := by
  have hu : IsUnit (Polynomial.C k) := hk.map Polynomial.C
  exact ⟨fun q => ⟨0, hu.dvd⟩, fun q _ => hu.dvd⟩

private theorem coeffKernel {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (k : R) (hf : ∀ t, k ∣ t ↔ f t = 0) (q : R[X]) :
    Polynomial.C k ∣ q ↔ q.map f = 0 := by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  constructor
  · intro h
    ext i
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using (hf _).mp (h i)
  · intro h i
    apply (hf _).mpr
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
      congrArg (fun t : S[X] => t.coeff i) h

private theorem substMod_root (p : (ℂ[X])[X]) (a b c : ℂ) (hb : b ≠ 0)
    (hp : p.map (Polynomial.evalRingHom a) = Polynomial.C b * Polynomial.X + Polynomial.C c) :
    SubstMod p (Polynomial.X - Polynomial.C a) := by
  let f := Polynomial.evalRingHom a
  let v : ℂ[X] := Polynomial.C b⁻¹ * (Polynomial.X - Polynomial.C c)
  have hl : Polynomial.C b⁻¹ * Polynomial.C b = (1 : ℂ[X]) := by
    rw [← map_mul, inv_mul_cancel₀ hb, map_one]
  have hr : Polynomial.C b * Polynomial.C b⁻¹ = (1 : ℂ[X]) := by
    rw [mul_comm, hl]
  change p.map f = _ at hp
  have hvp : v.comp (p.map f) = Polynomial.X := by
    rw [hp]
    simp only [v, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp,
      Polynomial.X_comp, add_sub_cancel_right, ← mul_assoc, hl, one_mul]
  have hpv : (p.map f).comp v = Polynomial.X := by
    rw [hp]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_comp, v, ← mul_assoc, hr, one_mul, sub_add_cancel]
  have hm := coeffKernel f (Polynomial.X - Polynomial.C a)
    (fun t => Polynomial.dvd_iff_isRoot.trans Polynomial.IsRoot.def)
  constructor
  · intro q
    have hs : Function.Surjective f := fun t => ⟨Polynomial.C t, by simp [f]⟩
    obtain ⟨d, hd⟩ := Polynomial.map_surjective f hs ((q.map f).comp v)
    refine ⟨d, (hm _).mpr ?_⟩
    rw [Polynomial.map_sub, Polynomial.map_comp, hd, Polynomial.comp_assoc, hvp,
      Polynomial.comp_X, sub_self]
  · intro q h
    apply (hm _).mpr
    have e := congrArg (fun t : ℂ[X] => t.comp v) ((hm _).mp h)
    simpa only [Polynomial.map_comp, Polynomial.comp_assoc, hpv,
      Polynomial.comp_X, Polynomial.zero_comp] using e

private theorem substMod_inverse {R : Type*} [CommRing R] (p : R[X]) (k : R)
    (s : SubstMod p k) : ∃ d : R[X], Polynomial.C k ∣ d.comp p - Polynomial.X ∧
      Polynomial.C k ∣ p.comp d - Polynomial.X := by
  obtain ⟨d, hd⟩ := s.1 Polynomial.X
  let f := Ideal.Quotient.mk (Ideal.span {k})
  have hm := coeffKernel f k (fun t =>
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm)
  refine ⟨d, dvd_sub_comm.mp hd, s.2 _ ((hm _).mpr ?_)⟩
  have e := (hm _).mp (dvd_sub_comm.mp hd)
  rw [Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_X, sub_eq_zero] at e
  rw [Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_X,
    Polynomial.sub_comp, Polynomial.X_comp, Polynomial.comp_assoc, e, Polynomial.comp_X, sub_self]

theorem inverse_mod_of_linear_fibers (k : ℂ[X]) (hk : k ≠ 0) (p : (ℂ[X])[X])
    (h : ∀ a : ℂ, k.IsRoot a → ∃ b c : ℂ, b ≠ 0 ∧
      p.map (Polynomial.evalRingHom a) = Polynomial.C b * Polynomial.X + Polynomial.C c) :
    ∃ d : (ℂ[X])[X], Polynomial.C k ∣ d.comp p - Polynomial.X ∧
      Polynomial.C k ∣ p.comp d - Polynomial.X := by
  apply substMod_inverse
  have prod (s : Multiset ℂ) (hs : ∀ a ∈ s, k.IsRoot a) :
      SubstMod p (s.map (fun a => Polynomial.X - Polynomial.C a)).prod := by
    induction s using Multiset.induction_on with
    | empty => simpa using substMod_unit p (isUnit_one : IsUnit (1 : ℂ[X]))
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      obtain ⟨b, c, hb, hp⟩ := h a (hs a (by simp))
      exact substMod_mul p (Polynomial.X_sub_C_ne_zero a) (substMod_root p a b c hb hp)
        (ih (fun t ht => hs t (by simp [ht])))
  have hp := prod k.roots (fun a ha => (Polynomial.mem_roots hk).mp ha)
  have hu : IsUnit (Polynomial.C k.leadingCoeff) :=
    (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hk)).map Polynomial.C
  rw [(IsAlgClosed.splits k).eq_prod_roots]
  exact substMod_mul p hu.ne_zero (substMod_unit p hu) hp



end Problem
