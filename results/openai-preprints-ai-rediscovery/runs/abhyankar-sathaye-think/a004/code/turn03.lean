import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F

-- library carried over from abhyankar-sathaye-v3-r1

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

/-- Away from one proper hypersurface of the base, the degree bound in
`quotientChart_bounded_curve_locus` is automatic. This does not require the
quotient hypothesis: restricting the `n + 1` chart functions to `X i = 0`
already gives a polynomial relation in `n` variables. -/
theorem chart_generic_curve_degree_bound (n : ℕ)
    (s : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (F : MvPolynomial (Fin (n + 1)) ℂ) (i : Fin (n + 1)) :
    ∃ (d : ℕ) (b : MvPolynomial (Fin n) ℂ), b ≠ 0 ∧
      ∀ (v : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ)
        (c : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] Polynomial ℂ),
        (∀ a, c (s a) = Polynomial.C (v a)) →
        v b ≠ 0 → 0 < (c F).natDegree →
        (c (MvPolynomial.X i)).natDegree ≤ d * (c F).natDegree := by
  classical
  let A := MvPolynomial (Fin (n + 1)) ℂ
  let B := MvPolynomial (Fin n) ℂ
  let E : A ≃ₐ[ℂ] Polynomial B :=
    (MvPolynomial.renameEquiv ℂ (Equiv.swap i 0)).trans (MvPolynomial.finSuccEquiv ℂ n)
  have hX : E (MvPolynomial.X i) = Polynomial.X := by
    change MvPolynomial.finSuccEquiv ℂ n
      (MvPolynomial.rename (Equiv.swap i 0) (MvPolynomial.X i)) = _
    simp
  let g : Polynomial B →ₐ[ℂ] A :=
    { toRingHom := Polynomial.eval₂RingHom s.toRingHom F
      commutes' := by
        intro z
        change Polynomial.eval₂ s.toRingHom F (Polynomial.C (MvPolynomial.C z)) =
          MvPolynomial.C z
        simpa only [Polynomial.eval₂_C] using s.commutes z }
  let o : Polynomial B →ₐ[ℂ] B :=
    { toRingHom := Polynomial.evalRingHom (0 : B)
      commutes' := by
        intro z
        change (Polynomial.C (MvPolynomial.C z)).eval (0 : B) = MvPolynomial.C z
        simp }
  let h : A →ₐ[ℂ] B := ((o.comp E.toAlgHom).comp g).comp E.toAlgHom
  have hnot : ¬ Function.Injective h := by
    intro hi
    have hai : AlgebraicIndependent ℂ (fun j : Fin (n + 1) => h (MvPolynomial.X j)) := by
      have he : MvPolynomial.aeval (fun j : Fin (n + 1) => h (MvPolynomial.X j)) = h := by
        apply MvPolynomial.algHom_ext
        intro j
        simp
      change Function.Injective (MvPolynomial.aeval (fun j : Fin (n + 1) => h (MvPolynomial.X j)))
      rwa [he]
    have hle : Cardinal.mk (Fin (n + 1)) ≤ Algebra.trdeg ℂ B := by
      first
      | exact hai.cardinalMk_le_trdeg
      | simpa using hai.lift_cardinalMk_le_trdeg
      | exact?
    rw [← (IsTranscendenceBasis.mvPolynomial (Fin n) ℂ).cardinalMk_eq_trdeg] at hle
    simp only [Cardinal.mk_fin] at hle
    have : n + 1 ≤ n := by exact_mod_cast hle
    omega
  obtain ⟨a, a', haa, hne⟩ : ∃ a a' : A, h a = h a' ∧ a ≠ a' := by
    by_contra! hall
    exact hnot (fun _ _ he => hall _ _ he)
  let p := E (a - a')
  have hp : p ≠ 0 := by
    intro he
    exact hne (sub_eq_zero.mp (E.injective (he.trans (map_zero E).symm)))
  have hz : (E (g p)).eval 0 = 0 := by
    change h (a - a') = 0
    rw [map_sub, haa, sub_self]
  have hdvd : Polynomial.X ∣ E (g p) := by
    apply Polynomial.X_dvd_iff.mpr
    simpa using hz
  have hd : MvPolynomial.X i ∣ g p := by
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨E.symm t, E.injective ?_⟩
    simpa only [map_mul, hX, E.apply_symm_apply] using ht
  refine ⟨p.natDegree, p.leadingCoeff, Polynomial.leadingCoeff_ne_zero.mpr hp, ?_⟩
  intro v c hc hv hF
  have hval (w : Polynomial B) : c (g w) = (w.map v.toRingHom).comp (c F) := by
    induction w using Polynomial.induction_on' with
    | add w z hw hz =>
      simp only [map_add, Polynomial.map_add, Polynomial.add_comp, hw, hz]
    | monomial k r =>
      have hC : g (Polynomial.C r) = s r := by
        change Polynomial.eval₂ s.toRingHom F (Polynomial.C r) = _
        simp
      have hT : g Polynomial.X = F := by
        change Polynomial.eval₂ s.toRingHom F Polynomial.X = _
        simp
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, hC, hT, hc, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.mul_comp,
        Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp]
  have hpmap : p.map v.toRingHom ≠ 0 := by
    intro he
    have hh := congrArg (fun z : Polynomial ℂ => z.coeff p.natDegree) he
    apply hv
    simpa [Polynomial.leadingCoeff] using hh
  have hvalne : (p.map v.toRingHom).comp (c F) ≠ 0 := by
    intro he
    have hh := congrArg Polynomial.natDegree he
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_zero] at hh
    have hz' : (p.map v.toRingHom).natDegree = 0 :=
      (Nat.mul_eq_zero.mp hh).resolve_right (Nat.ne_of_gt hF)
    have hconst := Polynomial.eq_C_of_natDegree_eq_zero hz'
    rw [hconst, Polynomial.C_comp] at he
    exact hpmap (hconst.trans he)
  have hdal : c (MvPolynomial.X i) ∣ c (g p) := by
    obtain ⟨t, ht⟩ := hd
    exact ⟨c t, by rw [ht, map_mul]⟩
  calc
    (c (MvPolynomial.X i)).natDegree ≤ (c (g p)).natDegree :=
      Polynomial.natDegree_le_of_dvd hdal (by rwa [hval])
    _ = (p.map v.toRingHom).natDegree * (c F).natDegree := by
      rw [hval, Polynomial.natDegree_comp]
    _ ≤ p.natDegree * (c F).natDegree :=
      Nat.mul_le_mul_right _ (by apply Polynomial.natDegree_map_le)



end Problem
