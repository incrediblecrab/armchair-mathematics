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

section Slice
variable {A : Type*} [CommRing A] [Algebra ℂ A]

def sliceConstants (D : Derivation ℂ A A) : Subalgebra ℂ A where
  carrier := {a | D a = 0}
  add_mem' := by intro a b ha hb; exact (map_add D a b).trans (by rw [ha, hb, add_zero])
  mul_mem' := by intro a b ha hb; exact (D.leibniz a b).trans (by rw [ha, hb]; simp)
  algebraMap_mem' := D.map_algebraMap

theorem slicePrimitive (S : Type*) [CommRing S] [Algebra ℂ S] (p : Polynomial S) :
    ∃ q : Polynomial S, q.derivative = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f, rfl⟩ := hp
    obtain ⟨g, rfl⟩ := hq
    exact ⟨f+g, Polynomial.derivative_add⟩
  | monomial n a =>
    have hn : (↑(n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hu : IsUnit (↑(n+1 : ℕ) : S) := by
      simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hn).map (algebraMap ℂ S)
    obtain ⟨b, hb⟩ := (hu.dvd : (↑(n+1 : ℕ) : S) ∣ a)
    refine ⟨Polynomial.monomial (n+1) b, ?_⟩
    simp [Polynomial.derivative_monomial, hb, mul_comm]

noncomputable def sliceEval (D : Derivation ℂ A A) (F : A) :
    Polynomial (sliceConstants D) →ₐ[ℂ] A :=
  (Polynomial.aeval (R := ↥(sliceConstants D)) F).restrictScalars ℂ

@[simp] theorem sliceEval_C (D : Derivation ℂ A A) (F : A) (a : sliceConstants D) :
    sliceEval D F (Polynomial.C a) = (a : A) :=
  Polynomial.aeval_C _ _

@[simp] theorem sliceEval_X (D : Derivation ℂ A A) (F : A) :
    sliceEval D F Polynomial.X = F :=
  Polynomial.aeval_X _

theorem sliceEval_deriv (D : Derivation ℂ A A) {F : A} (hF : D F = 1)
    (p : Polynomial (sliceConstants D)) :
    D (sliceEval D F p) = sliceEval D F p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    have ha : D (a : A) = 0 := a.property
    simp only [Polynomial.derivative_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul, map_pow, sliceEval_C, sliceEval_X, D.leibniz, D.leibniz_pow, ha, hF,
      smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring

theorem sliceEval_bijective [IsDomain A] [CharZero A] (D : Derivation ℂ A A) {F : A}
    (hF : D F = 1) (hD : ∀ a, ∃ k : ℕ, D^[k] a = 0) :
    Function.Bijective (sliceEval D F) := by
  let E := sliceEval D F
  have compat := sliceEval_deriv D hF
  have hz : ∀ (k : ℕ) (p : Polynomial (sliceConstants D)), p.natDegree = k →
      E p = 0 → p = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro p hk hp
      have hd : p.derivative = 0 := by
        by_cases hk' : p.natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero hk', Polynomial.derivative_C]
        apply ih _ (show p.derivative.natDegree < k by
          rw [← hk]; exact Polynomial.natDegree_derivative_lt hk') _ rfl
        change sliceEval D F p.derivative = 0
        rw [← compat, show sliceEval D F p = 0 from hp, map_zero]
      have hC := Polynomial.eq_C_of_derivative_eq_zero hd
      rw [hC] at hp ⊢
      have hc : p.coeff 0 = 0 := Subtype.ext (by simpa [E] using hp)
      rw [hc, map_zero]
  have hs : ∀ (k : ℕ) (a : A), D^[k] a = 0 → ∃ p, E p = a := by
    intro k
    induction k with
    | zero =>
      intro a ha
      exact ⟨0, E.map_zero.trans ha.symm⟩
    | succ k ih =>
      intro a ha
      obtain ⟨p, hp⟩ := ih (D a) (by simpa only [Function.iterate_succ_apply] using ha)
      obtain ⟨q, hq⟩ := slicePrimitive _ p
      have hker : D (a - E q) = 0 := by
        rw [map_sub, show D (E q) = E q.derivative from compat q, hq, hp, sub_self]
      refine ⟨Polynomial.C (⟨a - E q, hker⟩ : sliceConstants D) + q, ?_⟩
      rw [map_add]
      simpa only [E, sliceEval_C] using sub_add_cancel a (E q)
  constructor
  · intro p q hpq
    apply sub_eq_zero.mp
    apply hz _ _ rfl
    rw [map_sub, hpq, sub_self]
  · intro a
    obtain ⟨k, hk⟩ := hD a
    exact hs k a hk

noncomputable def sliceQuotientConstants [IsDomain A] [CharZero A]
    (D : Derivation ℂ A A) {F : A} (hF : D F = 1)
    (hD : ∀ a, ∃ k : ℕ, D^[k] a = 0) : (A ⧸ Ideal.span {F}) ≃ₐ[ℂ] sliceConstants D := by
  let E := AlgEquiv.ofBijective (sliceEval D F) (sliceEval_bijective D hF hD)
  let I : Ideal (Polynomial (sliceConstants D)) := Ideal.span {Polynomial.X - Polynomial.C 0}
  have heX : E Polynomial.X = F := sliceEval_X D F
  refine (Ideal.quotientEquivAlg I (Ideal.span {F}) E ?_).symm.trans
    ((Polynomial.quotientSpanXSubCAlgEquiv (0 : sliceConstants D)).restrictScalars ℂ)
  simp [I, Ideal.map_span, heX]

open MvPolynomial in
theorem isCoordinate_of_slice {m : ℕ} {F : MvPolynomial (Fin (m+1)) ℂ}
    (hQ : QuotientIsPolynomialRing (m+1) F)
    (D : Derivation ℂ (MvPolynomial (Fin (m+1)) ℂ) (MvPolynomial (Fin (m+1)) ℂ))
    (hD : ∀ a, ∃ k : ℕ, D^[k] a = 0) (hF : D F = 1) : IsCoordinate (m+1) F := by
  obtain ⟨e⟩ := hQ
  let L : sliceConstants D ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
    (sliceQuotientConstants D hF hD).symm.trans e
  let E := AlgEquiv.ofBijective (sliceEval D F) (sliceEval_bijective D hF hD)
  refine ⟨(finSuccEquiv ℂ m).trans ((Polynomial.mapAlgEquiv L.symm).trans E), 0, ?_⟩
  change E ((Polynomial.mapAlgEquiv L.symm) (finSuccEquiv ℂ m (X 0))) = F
  have hm : Polynomial.mapAlgEquiv L.symm Polynomial.X = Polynomial.X := Polynomial.map_X _
  rw [finSuccEquiv_X_zero, hm]
  exact sliceEval_X D F
end Slice



end Problem
