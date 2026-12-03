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

theorem isCoordinate_of_generic_polynomial_curve
    {n : ℕ} {K : Type*} [Field K] [Algebra ℂ K]
    (F : MvPolynomial (Fin (n + 1)) ℂ)
    (e : (MvPolynomial (Fin (n + 1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ]
      MvPolynomial (Fin n) ℂ)
    (s : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (hs : ∀ b, e (Ideal.Quotient.mk (Ideal.span {F}) (s b)) = b)
    (j : MvPolynomial (Fin n) ℂ →ₐ[ℂ] K) (hj : Function.Injective j)
    (γ : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] Polynomial K)
    (hγs : ∀ b, γ (s b) = Polynomial.C (j b))
    (hpos : 0 < (γ F).natDegree) :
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
  have hγF : γ F ≠ 0 := by
    intro h
    simp [h] at hpos
  have hF : F ≠ 0 := by
    intro h
    exact hγF (by rw [h, map_zero])
  have hamb : 0 < F.totalDegree := by
    have hQ : QuotientIsPolynomialRing (n + 1) F := ⟨e⟩
    first
    | exact _root_.Problem.Problem.quotientPolynomial_totalDegree_pos
        (n := n + 1) (by omega) hQ
    | exact _root_.Problem.quotientPolynomial_totalDegree_pos
        (n := n + 1) (by omega) hQ

  have drop (z w : A) (hw : z - s (π z) = F * w) (hne : γ w ≠ 0) :
      (γ w).natDegree < (γ z).natDegree := by
    have hh := congrArg γ hw
    rw [map_sub, hγs, map_mul] at hh
    have hle : (γ z - Polynomial.C (j (π z))).natDegree ≤
        max (γ z).natDegree (Polynomial.C (j (π z))).natDegree := by
      first | exact Polynomial.natDegree_sub_le .. | exact?
    rw [Polynomial.natDegree_C, Nat.max_zero, hh, Polynomial.natDegree_mul hγF hne] at hle
    omega

  -- A polynomial invisible on the curve is divisible by F with invisible quotient.
  have kerCurve (m : ℕ) : ∀ z : A, z.totalDegree < m → γ z = 0 → z = 0 := by
    induction m with
    | zero =>
      intro z hz
      omega
    | succ m ih =>
      intro z hz hγz
      obtain ⟨w, hw⟩ := hsplit z
      have hγw : γ w = 0 := by
        by_contra hn
        have hlt := drop z w hw hn
        simp [hγz] at hlt
      have hh := congrArg γ hw
      simp only [map_sub, hγz, hγs, map_mul, hγw, mul_zero, zero_sub, neg_eq_zero] at hh
      have hc : j (π z) = 0 := by
        simpa using congrArg (fun q : Polynomial K => q.coeff 0) hh
      have hc' : π z = 0 := hj (by simpa only [map_zero] using hc)
      rw [hc', map_zero, sub_zero] at hw
      by_cases hw0 : w = 0
      · simpa only [hw0, mul_zero] using hw
      have ht := congrArg MvPolynomial.totalDegree hw
      rw [MvPolynomial.totalDegree_mul_of_isDomain hF hw0] at ht
      exact (hw0 (ih w (by omega) hγw)).elim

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

  have expand (d : ℕ) : ∀ z : A, (γ z).natDegree < d →
      ∃ p : Polynomial B, E p = z := by
    induction d with
    | zero =>
      intro z hz
      omega
    | succ d ih =>
      intro z hz
      obtain ⟨w, hw⟩ := hsplit z
      by_cases hγw : γ w = 0
      · have hw0 := kerCurve _ w (Nat.lt_succ_self _) hγw
        rw [hw0, mul_zero, sub_eq_zero] at hw
        exact ⟨Polynomial.C (π z), (EC _).trans hw.symm⟩
      have hlt := drop z w hw hγw
      obtain ⟨p, hp⟩ := ih w (by omega)
      refine ⟨Polynomial.C (π z) + Polynomial.X * p, ?_⟩
      rw [map_add, map_mul, EC, EX, hp, ← hw] <;> abel

  have kerE (d : ℕ) : ∀ p : Polynomial B, p.natDegree < d → E p = 0 → p = 0 := by
    induction d with
    | zero =>
      intro p hp
      omega
    | succ d ih =>
      intro p hp he
      have hdec : p.divX * Polynomial.X + Polynomial.C (p.coeff 0) = p :=
        Polynomial.divX_mul_X_add p
      have hh : E p.divX * F + s (p.coeff 0) = 0 := calc
        _ = E (p.divX * Polynomial.X + Polynomial.C (p.coeff 0)) := by
          rw [map_add, map_mul, EC, EX]
        _ = 0 := (congrArg E hdec).trans he
      have hc : p.coeff 0 = 0 := by
        simpa only [map_add, map_mul, πF, πs, mul_zero, zero_add, map_zero] using
          congrArg π hh
      by_cases hd : p.natDegree = 0
      · exact (Polynomial.eq_C_of_natDegree_eq_zero hd).trans (by rw [hc, map_zero])
      have hw : E p.divX = 0 := by
        rw [hc, map_zero, add_zero] at hh
        exact (mul_eq_zero.mp hh).resolve_right hF
      have hlt : p.divX.natDegree < d := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
        omega
      simpa only [ih _ hlt hw, hc, zero_mul, map_zero, add_zero] using hdec.symm
  have hinj : Function.Injective E := by
    intro p q hpq
    apply sub_eq_zero.mp
    apply kerE _ _ (Nat.lt_succ_self _)
    rw [map_sub, hpq, sub_self]
  have hsur : Function.Surjective E := fun z => expand _ z (Nat.lt_succ_self _)
  refine ⟨(MvPolynomial.finSuccEquiv ℂ n).trans
    (AlgEquiv.ofBijective E ⟨hinj, hsur⟩), (0 : Fin (n + 1)), ?_⟩
  change E ((MvPolynomial.finSuccEquiv ℂ n) (MvPolynomial.X (0 : Fin (n + 1)))) = F
  refine (congrArg E ?_).trans EX
  exact MvPolynomial.finSuccEquiv_X_zero ..



end Problem
