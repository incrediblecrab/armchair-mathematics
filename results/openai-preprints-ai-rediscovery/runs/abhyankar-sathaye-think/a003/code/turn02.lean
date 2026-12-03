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

theorem isCoordinate_of_quotientChart_coeff_denominators
    {n : ℕ} (F : MvPolynomial (Fin (n + 1)) ℂ)
    (e : (MvPolynomial (Fin (n + 1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ]
      MvPolynomial (Fin n) ℂ)
    (s : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (hs : ∀ b, e (Ideal.Quotient.mk (Ideal.span {F}) (s b)) = b)
    (hg : ∀ i : Fin (n + 1), ∃ (b : MvPolynomial (Fin n) ℂ)
      (p : Polynomial (MvPolynomial (Fin n) ℂ)), b ≠ 0 ∧
        s b * MvPolynomial.X i = p.eval₂ s.toRingHom F) :
    IsCoordinate (n + 1) F := by
  classical
  let A := MvPolynomial (Fin (n + 1)) ℂ
  let B := MvPolynomial (Fin n) ℂ
  let π : A →ₐ[ℂ] B := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have πs (b : B) : π (s b) = b := hs b
  have πF : π F = 0 := by
    have hz : Ideal.Quotient.mk (Ideal.span {F}) F = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    change e (Ideal.Quotient.mk (Ideal.span {F}) F) = 0
    rw [hz, map_zero]
  have hsplit (z : A) : ∃ w : A, z - s (π z) = F * w := by
    have hq : Ideal.Quotient.mk (Ideal.span {F}) z =
        Ideal.Quotient.mk (Ideal.span {F}) (s (π z)) :=
      e.injective (hs (π z)).symm
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq)
  have hF : F ≠ 0 := by
    have hQ : QuotientIsPolynomialRing (n + 1) F := ⟨e⟩
    have hpos : 0 < F.totalDegree := by
      first
      | exact _root_.Problem.Problem.quotientPolynomial_totalDegree_pos
          (n := n + 1) (by omega) hQ
      | exact _root_.Problem.quotientPolynomial_totalDegree_pos
          (n := n + 1) (by omega) hQ
    intro hz
    simp [hz] at hpos
  let E : Polynomial B →ₐ[ℂ] A :=
    { toRingHom := Polynomial.eval₂RingHom s.toRingHom F
      commutes' := fun c => by
        change Polynomial.eval₂ s.toRingHom F (Polynomial.C (algebraMap ℂ B c)) =
          algebraMap ℂ A c
        rw [Polynomial.eval₂_C]
        exact s.commutes c }
  have EC (c : B) : E (Polynomial.C c) = s c := by
    change Polynomial.eval₂ s.toRingHom F (Polynomial.C c) = s c
    simp
  have EX : E Polynomial.X = F := by
    change Polynomial.eval₂ s.toRingHom F Polynomial.X = F
    simp
  have denom (b : B) (d : ℕ) :
      ∀ p : Polynomial B, p.natDegree < d → ∀ z : A,
        s b * z = E p → Polynomial.C b ∣ p := by
    induction d with
    | zero =>
      intro p hp
      omega
    | succ d ih =>
      intro p hp z hz
      have hdec : p.divX * Polynomial.X + Polynomial.C (p.coeff 0) = p := by
        first | exact Polynomial.divX_mul_X_add p | exact?
      have hred : s b * z = E p.divX * F + s (p.coeff 0) := calc
        s b * z = E p := hz
        _ = E (p.divX * Polynomial.X + Polynomial.C (p.coeff 0)) :=
          congrArg E hdec.symm
        _ = _ := by rw [map_add, map_mul, EX, EC]
      have hc : b * π z = p.coeff 0 := by
        simpa only [map_add, map_mul, πs, πF, mul_zero, zero_add] using
          congrArg π hred
      by_cases hp0 : p.natDegree = 0
      · have he : p = Polynomial.C (p.coeff 0) := by
          first | exact Polynomial.eq_C_of_natDegree_eq_zero hp0 | exact?
        exact ⟨Polynomial.C (π z), he.trans (by rw [← hc, map_mul])⟩
      obtain ⟨w, hw⟩ := hsplit z
      have hcancel : s b * w = E p.divX := by
        apply mul_left_cancel₀ hF
        calc
          F * (s b * w) = s b * (F * w) := by ring
          _ = s b * (z - s (π z)) := by rw [hw]
          _ = E p.divX * F := by
            rw [mul_sub, ← map_mul s b (π z), hc, hred] <;> abel
          _ = F * E p.divX := mul_comm _ _
      have hlt : p.divX.natDegree < p.natDegree := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
        omega
      obtain ⟨q, hq⟩ := ih p.divX (by omega) w hcancel
      refine ⟨q * Polynomial.X + Polynomial.C (π z), hdec.symm.trans ?_⟩
      rw [hq, ← hc, map_mul] <;> ring
  have hker (p : Polynomial B) (hp : E p = 0) : p = 0 := by
    have hd := denom 0 _ p (Nat.lt_succ_self _) 0 (by rw [hp, mul_zero])
    simpa using hd
  have hinj : Function.Injective E := by
    intro p q hpq
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, hpq, sub_self]
  have hX (i : Fin (n + 1)) : MvPolynomial.X i ∈ E.range := by
    obtain ⟨b, p, hb, hp⟩ := hg i
    have he : s b * MvPolynomial.X i = E p := hp
    obtain ⟨q, hq⟩ := denom b _ p (Nat.lt_succ_self _) _ he
    have hsb : s b ≠ 0 := by
      intro h
      apply hb
      simpa only [πs, map_zero] using congrArg π h
    refine ⟨q, mul_left_cancel₀ hsb ?_⟩
    calc
      s b * E q = E (Polynomial.C b * q) := by rw [map_mul, EC]
      _ = E p := congrArg E hq.symm
      _ = s b * MvPolynomial.X i := he.symm
  have hsur : Function.Surjective E := by
    intro z
    change z ∈ E.range
    induction z using MvPolynomial.induction_on
    · exact E.range.algebraMap_mem _
    · apply E.range.add_mem <;> assumption
    · apply E.range.mul_mem
      · assumption
      · apply hX
  refine ⟨(MvPolynomial.finSuccEquiv ℂ n).trans
    (AlgEquiv.ofBijective E ⟨hinj, hsur⟩), (0 : Fin (n + 1)), ?_⟩
  change E ((MvPolynomial.finSuccEquiv ℂ n) (MvPolynomial.X (0 : Fin (n + 1)))) = F
  refine (congrArg E ?_).trans EX
  change (MvPolynomial.finSuccEquiv ℂ n) (MvPolynomial.X (0 : Fin (n + 1))) =
    Polynomial.X
  first
  | exact MvPolynomial.finSuccEquiv_X_zero ..
  | solve | simp [MvPolynomial.finSuccEquiv_apply]
  | solve | simp [MvPolynomial.finSuccEquiv]
  | exact?



end Problem
