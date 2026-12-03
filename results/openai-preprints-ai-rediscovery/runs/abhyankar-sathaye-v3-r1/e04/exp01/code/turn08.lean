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

theorem scalarStable_pow_card {K ι : Type*} [Field K] [Nonempty ι]
    (s : Finset (ι → K)) {z : K} (hz : z ≠ 0)
    (h0 : (0 : ι → K) ∉ s)
    (hs : ∀ v ∈ s, (fun i => z * v i) ∈ s) :
    z ^ s.card = 1 := by
  classical
  let T (v : ↥s) : ↥s := ⟨_, hs v.val v.property⟩
  have hinj : Function.Injective T := by
    intro v w h
    apply Subtype.ext
    funext i
    exact mul_left_cancel₀ hz (congrArg (fun u : ↥s => u.val i) h)
  let e : ↥s ≃ ↥s := Equiv.ofBijective T ⟨hinj, Finite.surjective_of_injective hinj⟩
  let supp (v : ↥s) : Set ι := {i | v.val i ≠ 0}
  let idx (U : Set ι) : ι :=
    if h : U.Nonempty then h.choose else Classical.arbitrary ι
  have hnonempty (v : ↥s) : (supp v).Nonempty := by
    by_contra h
    have hv : v.val = 0 := by
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    exact h0 (hv ▸ v.property)
  let w (v : ↥s) : K := v.val (idx (supp v))
  have hw (v : ↥s) : w v ≠ 0 := by
    change idx (supp v) ∈ supp v
    simpa only [idx, dite_eq_left (hnonempty v)] using (hnonempty v).choose_spec
  have he (v : ↥s) : w (e v) = z * w v := by
    have hset : supp (e v) = supp v := by
      ext i
      change z * v.val i ≠ 0 ↔ v.val i ≠ 0
      simp [hz]
    change z * v.val (idx (supp (e v))) = z * v.val (idx (supp v))
    rw [hset]
  have hprod : (∏ v : ↥s, w v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun v _ => hw v)
  have heq := e.prod_comp w
  simp only [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe] at heq
  exact mul_right_cancel₀ hprod (heq.trans (one_mul _).symm)

theorem scalarStable_card_ne_field_pow {K ι : Type*} [Field K] [Fintype K] [Nonempty ι]
    (s : Finset (ι → K)) {z : K} (hz : z ≠ 0) (hz1 : z ≠ 1)
    (h0 : (0 : ι → K) ∉ s)
    (hs : ∀ v ∈ s, (fun i => z * v i) ∈ s) (d : ℕ) :
    s.card ≠ Fintype.card K ^ d := by
  intro hc
  have hfrob (j : ℕ) : z ^ (Fintype.card K ^ j) = z := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, ih, FiniteField.pow_card]
  have he := scalarStable_pow_card s hz h0 hs
  rw [hc, hfrob] at he
  exact hz1 he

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

structure FiberChart {R σ τ : Type*} [CommRing R] (F : MvPolynomial σ R) where
  a : σ → MvPolynomial τ R
  b : τ → MvPolynomial σ R
  H : σ → MvPolynomial σ R
  vanish : bind₁ a F = 0
  leftInv : ∀ j, bind₁ a (b j) = X j
  rightMod : ∀ i, X i - bind₁ b (a i) = F * H i

theorem chart_of_quotient {R σ τ : Type*} [CommRing R] (F : MvPolynomial σ R)
    (e : (MvPolynomial σ R ⧸ Ideal.span {F}) ≃ₐ[R] MvPolynomial τ R) :
    Nonempty (FiberChart (τ := τ) F) := by
  classical
  let q := Ideal.Quotient.mkₐ R (Ideal.span {F})
  let a (i : σ) := e (q (X i))
  have he : bind₁ a = e.toAlgHom.comp q := by ext i; simp [a]
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  choose b hb using fun j : τ => hq (e.symm (X j))
  have he' : q.comp (bind₁ b) = e.symm.toAlgHom := by ext j; simpa using hb j
  have hz : q F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hr (i : σ) : ∃ h, X i - bind₁ b (a i) = F * h := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq.mp
    change q (X i) = (q.comp (bind₁ b)) (a i)
    simp [he', a]
  choose H hH using hr
  refine ⟨⟨a, b, H, ?_, ?_, hH⟩⟩
  · simp [he, hz]
  · intro j
    simp [he, hb]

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

noncomputable def FiberChart.baseChange {R S σ τ : Type*} [CommRing R] [CommRing S]
    {F : MvPolynomial σ R} (c : FiberChart (τ := τ) F) (f : R →+* S) :
    FiberChart (τ := τ) (map f F) where
  a i := map f (c.a i)
  b j := map f (c.b j)
  H i := map f (c.H i)
  vanish := by simp only [← map_bind₁, c.vanish, map_zero]
  leftInv j := by rw [← map_bind₁, c.leftInv, map_X]
  rightMod i := by
    simpa only [map_sub, map_X, map_bind₁, map_mul] using congrArg (map f) (c.rightMod i)

noncomputable def FiberChart.coeffSet {R σ τ : Type*} [CommRing R] [Fintype σ] [Fintype τ]
    {F : MvPolynomial σ R} (c : FiberChart (τ := τ) F) : Finset R := by
  classical
  exact F.coeffs ∪ ((Finset.univ.biUnion fun i => (c.a i).coeffs) ∪
    ((Finset.univ.biUnion fun j => (c.b j).coeffs) ∪
     (Finset.univ.biUnion fun i => (c.H i).coeffs)))

theorem FiberChart.descend {R σ τ : Type} [CommRing R] [Fintype σ] [Fintype τ]
    {F : MvPolynomial σ R} (c : FiberChart (τ := τ) F) (A : Subalgebra ℤ R)
    (hA : ∀ x ∈ c.coeffSet, x ∈ A) :
    ∃ F' : MvPolynomial σ A, map A.val.toRingHom F' = F ∧ Nonempty (FiberChart (τ := τ) F') := by
  classical
  let g : A →+* R := A.val.toRingHom
  have hg : Function.Injective g := fun _ _ h => Subtype.ext h
  have liftP {ι : Type} (P : MvPolynomial ι R) (hP : P.coeffs ⊆ c.coeffSet) :
      ∃ P' : MvPolynomial ι A, map g P' = P := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro x hx
    exact ⟨⟨x, hA x (hP hx)⟩, rfl⟩
  obtain ⟨F', hF'⟩ := liftP F (by intro x hx; exact Finset.mem_union_left _ hx)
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
  have inj (ι : Type) : Function.Injective (map (σ := ι) g) := map_injective g hg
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

theorem FiberChart.finite_scalar_obstruction {K σ τ : Type} [Field K] [Fintype K]
    [Nonempty σ] [Fintype σ] [Fintype τ] {F : MvPolynomial σ K}
    (c : FiberChart (τ := τ) F) {z : K} (hz : z ≠ 0) (hz1 : z ≠ 1)
    (h0 : constantCoeff F ≠ 0)
    (hs : ∀ v : σ → K, aeval (fun i => z * v i) F = aeval v F) : False := by
  classical
  let s := Finset.univ.filter fun v : σ → K => aeval v F = 0
  have hmem (v : σ → K) : v ∈ s ↔ aeval v F = 0 := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
  let e : (τ → K) ≃ ↥s :=
    c.pointEquiv.trans (Equiv.subtypeEquivRight fun v => (hmem v).symm)
  refine (scalarStable_card_ne_field_pow s hz hz1 ?_ ?_ (Fintype.card τ)) ?_
  · intro hm
    exact h0 (by simpa only [aeval_eq_eval, eval_zero] using (hmem 0).mp hm)
  · intro v hv
    exact (hmem _).mpr ((hs v).trans ((hmem v).mp hv))
  · simpa only [Fintype.card_coe, Fintype.card_fun] using (Fintype.card_congr e).symm

set_option maxHeartbeats 1600000 in
theorem not_quotient_of_degree_dvd {n p : ℕ} (hn : 1 ≤ n) (hp : 1 < p)
    (F : MvPolynomial (Fin n) ℂ) (h0 : constantCoeff F ≠ 0)
    (hdeg : ∀ d ∈ F.support, p ∣ ∑ i, d i) : ¬ QuotientIsPolynomialRing n F := by
  classical
  intro ⟨e⟩
  obtain ⟨c⟩ := chart_of_quotient F e
  let z := Complex.exp (2 * ↑Real.pi * Complex.I / ↑p)
  have hprim : IsPrimitiveRoot z p := Complex.isPrimitiveRoot_exp p (by omega)
  let D : Finset ℂ := c.coeffSet ∪ {z, (z - 1)⁻¹, (constantCoeff F)⁻¹, (p : ℂ)⁻¹}
  let A := Algebra.adjoin ℤ (D : Set ℂ)
  have gen {x : ℂ} (hx : x ∈ D) : x ∈ A := Algebra.subset_adjoin hx
  obtain ⟨F', hF', ⟨c'⟩⟩ := c.descend A (fun x hx => gen (Finset.mem_union_left _ hx))
  let g : A →+* ℂ := A.val.toRingHom
  change map g F' = F at hF'
  have hg : Function.Injective g := fun _ _ h => Subtype.ext h
  let za : A := ⟨z, gen (by simp [D])⟩
  let u : A := ⟨(z - 1)⁻¹, gen (by simp [D])⟩
  let v : A := ⟨(constantCoeff F)⁻¹, gen (by simp [D])⟩
  have huz : (za - 1) * u = 1 := by
    apply Subtype.ext
    exact mul_inv_cancel₀ (sub_ne_zero.mpr (hprim.ne_one hp))
  have hpow : za ^ p = 1 := by
    apply Subtype.ext
    exact hprim.pow_eq_one
  have hcc : g (constantCoeff F') = constantCoeff F :=
    (constantCoeff_map g F').symm.trans (congrArg constantCoeff hF')
  have huv : constantCoeff F' * v = 1 := by
    apply hg
    change g (constantCoeff F' * v) = g 1
    rw [map_mul, map_one, hcc]
    exact mul_inv_cancel₀ h0
  have hsup : F'.support = F.support :=
    (support_map_of_injective F' hg).symm.trans (congrArg MvPolynomial.support hF')
  haveI : Algebra.FiniteType ℤ A := Algebra.FiniteType.adjoin_of_finite D.finite_toSet
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let K := A ⧸ M
  letI : Field K := Ideal.Quotient.field M
  haveI : Finite K := scalarObstruction_finiteResidue A M
  letI : Fintype K := Fintype.ofFinite K
  let f : A →+* K := Ideal.Quotient.mk M
  have survive {a b : A} (h : a * b = 1) : f a ≠ 0 := by
    intro ha
    have he := congrArg f h
    simp [map_mul, ha] at he
  have hz1 : f za ≠ 1 := sub_ne_zero.mp (by simpa only [map_sub, map_one] using survive huz)
  have hzp : (f za) ^ p = 1 := by simpa only [map_pow, map_one] using congrArg f hpow
  have hz : f za ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : p ≠ 0)] at hzp
    exact zero_ne_one hzp
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply (c'.baseChange f).finite_scalar_obstruction hz hz1
  · exact (constantCoeff_map f F').symm ▸ survive huv
  · intro x
    refine scalar_eval_of_degree_dvd (map f F') (p := p) ?_ hzp x
    intro d hd
    apply hdeg d
    exact hsup ▸ support_map_subset f F' hd



end Problem
