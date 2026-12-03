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

#check Ideal.le_jacobson
#check Ideal.jacobson_le
#check Ideal.mem_jacobson_iff
#check Nat.exists_infinite_primes
#check Int.natAbs_dvd_natAbs
#check Int.natAbs_pos
#check MvPolynomial.bind₁_monomial
#check MvPolynomial.aeval_monomial
#check MvPolynomial.aeval_eq_eval
#check MvPolynomial.constantCoeff_map
#check MvPolynomial.coeff_zero_eq_constantCoeff

theorem scalarObstruction_intJacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro I hI
  refine le_antisymm ?_ I.le_jacobson
  by_cases hb : I = ⊥
  · subst I
    intro x hx
    apply Ideal.mem_bot.mpr
    by_contra hx0
    obtain ⟨p, hlarge, hprime⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    letI : Fact p.Prime := ⟨hprime⟩
    let J : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hle : (⊥ : Ideal ℤ).jacobson ≤ J := by
      apply sInf_le
      exact ⟨bot_le, Int.ideal_span_isMaximal_of_prime p⟩
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (hle hx : x ∈ J)
    have hd : p ∣ x.natAbs := ⟨k.natAbs, by simp [hk, Int.natAbs_mul]⟩
    exact (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hx0) (by omega)) hd
  · apply sInf_le
    exact ⟨le_rfl, hI.isMaximal hb⟩

theorem scalarObstruction_finiteResidue (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (I : Ideal A) [I.IsMaximal] : Finite (A ⧸ I) := by
  letI := Ideal.Quotient.field I
  let K := A ⧸ I
  haveI : IsJacobsonRing ℤ := scalarObstruction_intJacobson
  haveI : Algebra.FiniteType ℤ K :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ I) (Ideal.Quotient.mkₐ_surjective ℤ I)
  haveI : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hprime | rfl
  · letI : Fact p.Prime := ⟨hprime⟩
    letI := ZMod.algebra K p
    haveI : Module.Finite (ZMod p) K := Module.Finite.of_restrictScalars_finite ℤ (ZMod p) K
    exact Module.finite_of_finite (ZMod p) (M := K)
  · letI := CharP.charP_to_charZero K
    exact (Int.not_isField (isField_of_isIntegral_of_isField (S := K)
      (show Function.Injective (algebraMap ℤ K) from Int.cast_injective) (Field.toIsField K))).elim

open MvPolynomial

structure FiberChart {R σ τ : Type*} [CommRing R] (F : MvPolynomial σ R) where
  a : σ → MvPolynomial τ R
  b : τ → MvPolynomial σ R
  H : σ → MvPolynomial σ R
  vanish : bind₁ a F = 0
  leftInv : ∀ j, bind₁ a (b j) = X j
  rightMod : ∀ i, X i - bind₁ b (a i) = F * H i

def FiberChart.pointEquiv {R σ τ : Type*} [CommRing R] {F : MvPolynomial σ R}
    (c : FiberChart (τ := τ) F) : (τ → R) ≃ {v : σ → R // aeval v F = 0} where
  toFun t := ⟨fun i => aeval t (c.a i), by rw [← aeval_bind₁, c.vanish, map_zero]⟩
  invFun v j := aeval v.val (c.b j)
  left_inv t := by
    funext j
    change aeval (fun i => aeval t (c.a i)) (c.b j) = t j
    rw [← aeval_bind₁, c.leftInv, aeval_X]
  right_inv v := by
    apply Subtype.ext
    funext i
    change aeval (fun j => aeval v.val (c.b j)) (c.a i) = v.val i
    have h := congrArg (aeval v.val) (c.rightMod i)
    simp only [map_sub, aeval_X, map_mul, v.property, zero_mul] at h
    rw [← aeval_bind₁]
    exact (sub_eq_zero.mp h).symm



end Problem
