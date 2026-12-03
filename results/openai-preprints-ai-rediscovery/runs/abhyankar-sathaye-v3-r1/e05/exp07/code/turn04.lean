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

section OnePlace

variable {k B R K : Type*} [Field k] [CommRing B] [Algebra k B]
  [CommRing R] [Algebra k R] [Field K] [Algebra k K]

theorem onePlaceLift_bijective
    (b : B →ₐ[k] R) (F : R) (θ : R →ₐ[k] K[X]) (ι : B →ₐ[k] K)
    (hinj : Function.Injective θ) (hi : Function.Injective ι)
    (hX : θ F = Polynomial.X) (hb : ∀ s, θ (b s) = Polynomial.C (ι s))
    (hres : ∀ r : R, ∃ s : B, r - b s ∈ Ideal.span {F}) :
    Function.Bijective (Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)) := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  change Function.Bijective E
  have hEC (s : B) : E (Polynomial.C s) = b s := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have hEX : E Polynomial.X = F := by simp [E, Polynomial.eval₂AlgHom_apply]
  have hmap : θ.comp E = Polynomial.mapAlgHom ι := by
    apply Polynomial.algHom_ext'
    · apply DFunLike.ext
      intro s
      change θ (E (Polynomial.C s)) = Polynomial.map ι.toRingHom (Polynomial.C s)
      rw [hEC, hb, Polynomial.map_C]
      rfl
    · change θ (E Polynomial.X) = Polynomial.map ι.toRingHom Polynomial.X
      rw [hEX, hX, Polynomial.map_X]
  have hm (p : B[X]) : θ (E p) = Polynomial.map ι.toRingHom p :=
    DFunLike.congr_fun hmap p
  constructor
  · intro p q hpq
    apply Polynomial.map_injective ι.toRingHom hi
    rw [← hm, ← hm, hpq]
  · have lift : ∀ d : ℕ, ∀ r : R, (θ r).natDegree = d → ∃ p, E p = r := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro r hd
        obtain ⟨s, hs⟩ := hres r
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hs
        by_cases h0 : q = 0
        · rw [h0, mul_zero, sub_eq_zero] at hq
          exact ⟨Polynomial.C s, (hEC s).trans hq.symm⟩
        have hθq : θ q ≠ 0 := fun h => h0 (hinj (h.trans (map_zero θ).symm))
        have heq : θ r - θ (b s) = Polynomial.X * θ q := by
          simpa only [map_sub, map_mul, hX] using congrArg θ hq
        have hbound := Polynomial.natDegree_sub_le (θ r) (θ (b s))
        rw [heq, Polynomial.natDegree_X_mul hθq, hb, Polynomial.natDegree_C,
          Nat.max_zero, hd] at hbound
        obtain ⟨p, hp⟩ := ih _ (by omega : (θ q).natDegree < d) q rfl
        refine ⟨Polynomial.C s + Polynomial.X * p, ?_⟩
        rw [map_add, map_mul, hEC, hEX, hp, ← hq]
        abel
    exact fun r => lift _ r rfl

end OnePlace

theorem isCoordinate_of_onePlaceLift {m : ℕ} (F : MvPolynomial (Fin (m + 1)) ℂ)
    (e : (MvPolynomial (Fin (m + 1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ)
    (b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (hsec : ∀ s, e (Ideal.Quotient.mk (Ideal.span {F}) (b s)) = s)
    {K : Type*} [Field K] [Algebra ℂ K]
    (θ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] K[X])
    (ι : MvPolynomial (Fin m) ℂ →ₐ[ℂ] K)
    (hinj : Function.Injective θ) (hi : Function.Injective ι)
    (hX : θ F = Polynomial.X) (hb : ∀ s, θ (b s) = Polynomial.C (ι s)) :
    IsCoordinate (m + 1) F := by
  have hres (r : MvPolynomial (Fin (m + 1)) ℂ) :
      ∃ s, r - b s ∈ Ideal.span {F} := by
    refine ⟨e (Ideal.Quotient.mk (Ideal.span {F}) r), Ideal.Quotient.eq.mp (e.injective ?_)⟩
    exact (hsec _).symm
  let h := onePlaceLift_bijective b F θ ι hinj hi hX hb hres
  refine ⟨(MvPolynomial.finSuccEquiv ℂ m).trans (AlgEquiv.ofBijective _ h), 0, ?_⟩
  rw [AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero, AlgEquiv.ofBijective_apply]
  simp [Polynomial.eval₂AlgHom_apply]

#check Polynomial.natDegree_comp
#check Polynomial.natDegree_mul
#check Polynomial.eq_C_of_natDegree_eq_zero
#check Polynomial.comp_C
#check Polynomial.C_comp
#check Polynomial.X_comp
#check Polynomial.eval₂_eq_eval_map
#check IsFractionRing.div_surjective



end Problem
