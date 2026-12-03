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

section NormalDerivative
variable {A : Type*} [CommRing A] [Algebra ℂ A]

theorem normalIterAdd (D : Derivation ℂ A A) (r : ℕ) (a b : A) :
    D^[r] (a + b) = D^[r] a + D^[r] b := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, map_add]

theorem normalIterConstMul (D : Derivation ℂ A A) {a : A} (ha : D a = 0)
    (b : A) (r : ℕ) : D^[r] (a * b) = a * D^[r] b := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply', ih, D.leibniz, smul_eq_mul, ha, mul_zero,
      add_zero]

theorem normalIterTopMul (D : Derivation ℂ A A) :
    ∀ (i j : ℕ) (a b : A), D^[i+1] a = 0 → D^[j+1] b = 0 →
      D^[i+j] (a*b) = ((i+j).choose i : A) * D^[i] a * D^[j] b := by
  intro i
  induction i with
  | zero =>
    intro j a b ha hb
    have h : D a = 0 := by simpa using ha
    simp [normalIterConstMul D h]
  | succ i hi =>
    intro j
    induction j with
    | zero =>
      intro a b ha hb
      have h : D b = 0 := by simpa using hb
      rw [mul_comm a b, Nat.add_zero, normalIterConstMul D h]
      simp [mul_comm]
    | succ j hj =>
      intro a b ha hb
      have h₁ := hi (j+1) (D a) b (by rw [← Function.iterate_succ_apply]; exact ha) hb
      have h₂ := hj a (D b) ha (by rw [← Function.iterate_succ_apply]; exact hb)
      calc
        _ = D^[i.succ+j] (a * D b + D a * b) := by
          change D^[(i.succ+j).succ] (a * b) = _
          rw [Function.iterate_succ_apply]
          simp only [D.leibniz, smul_eq_mul, mul_comm b (D a)]
        _ = _ := by
          rw [normalIterAdd, h₂, show i.succ + j = i + j.succ by omega, h₁,
            show i.succ + j.succ = (i + j.succ).succ by omega,
            Nat.choose_succ_succ, Nat.cast_add]
          simp only [Function.iterate_succ_apply]
          ring

theorem normalIterVanish (D : Derivation ℂ A A) (a : A) {r s : ℕ}
    (hrs : r ≤ s) (hr : D^[r] a = 0) : D^[s] a = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
  rw [Nat.add_comm r k, Function.iterate_add_apply, hr]
  clear hrs
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

theorem normalLast (D : Derivation ℂ A A) (a : A) (ha : a ≠ 0)
    (hn : ∃ n : ℕ, D^[n] a = 0) : ∃ i : ℕ, D^[i] a ≠ 0 ∧ D^[i+1] a = 0 := by
  classical
  have hh := Nat.find_spec hn
  cases he : Nat.find hn with
  | zero => rw [he] at hh; exact (ha hh).elim
  | succ i =>
    refine ⟨i, fun h => ?_, he ▸ hh⟩
    have ht := Nat.find_min' hn h
    omega

theorem normalDerivative_exact [IsDomain A] [CharZero A] (D : Derivation ℂ A A)
    {F K c : A} (hF : ∃ n : ℕ, D^[n] F = 0) (hK : ∃ n : ℕ, D^[n] K = 0)
    (hc : D c = 0) (hn : D F ≠ 0) (h : D F = c + F*K) : K = 0 := by
  by_contra hk
  have hf : F ≠ 0 := by rintro rfl; exact hn (map_zero D)
  obtain ⟨i, hfi, hi⟩ := normalLast D F hf hF
  obtain ⟨j, hkj, hj⟩ := normalLast D K hk hK
  have hip : i ≠ 0 := by rintro rfl; exact hn (by simpa using hi)
  have hc' : D^[i+j] c = 0 := normalIterVanish D c (r := 1) (by omega) (by simpa using hc)
  have hl : D^[i+j] (D F) = 0 := by
    rw [← Function.iterate_succ_apply]
    exact normalIterVanish D F (by omega) hi
  rw [h, normalIterAdd, hc', zero_add, normalIterTopMul D i j F K hi hj] at hl
  have hcast : ((i+j).choose i : A) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show i ≤ i+j by omega)).ne'
  exact (mul_ne_zero (mul_ne_zero hcast hfi) hkj) hl

theorem normalIterSmul (D : Derivation ℂ A A) (s : ℂ) (a : A) (k : ℕ) :
    (s • D)^[k] a = s^k • D^[k] a := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply', Derivation.smul_apply, ih]
    rw [show D (s^k • D^[k] a) = s^k • D (D^[k] a) from D.toLinearMap.map_smul _ _,
      smul_smul, pow_succ']
end NormalDerivative

open MvPolynomial in
theorem normalDerivative_of_residue {n : ℕ} {F : MvPolynomial (Fin n) ℂ}
    (hF : QuotientIsPolynomialRing n F)
    (D : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ))
    (hD : ∀ a, ∃ k : ℕ, D^[k] a = 0) {c : ℂ} (hc : c ≠ 0)
    (h : Ideal.Quotient.mk (Ideal.span {F}) (D F) =
         Ideal.Quotient.mk (Ideal.span {F}) (C c)) : D F = C c := by
  obtain ⟨e⟩ := hF
  let ψ := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have hψ : ψ (D F) = C c := (congrArg e h).trans (ψ.commutes c)
  have hn : D F ≠ 0 := by
    intro hz
    apply hc
    apply MvPolynomial.C_injective (σ := Fin (n-1))
    simpa [hz] using hψ.symm
  obtain ⟨K, hK⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  have he : D F = C c + F*K := by rw [← hK]; abel
  have hk := normalDerivative_exact D (hD F) (hD K) (D.map_algebraMap c) hn he
  simpa [hk] using he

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
    simp [hb, mul_comm]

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
  have mulX (q : Polynomial (sliceConstants D))
      (hq : D (sliceEval D F q) = sliceEval D F q.derivative) :
      D (sliceEval D F (q * Polynomial.X)) =
        sliceEval D F (q * Polynomial.X).derivative := by
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X, map_add, map_mul,
      sliceEval_X, map_one, D.leibniz, smul_eq_mul, hF, hq, mul_one] <;> ring
  induction p using Polynomial.induction_on with
  | C a =>
    simpa only [sliceEval_C, Polynomial.derivative_C, map_zero] using
      (show D (a : A) = 0 from a.property)
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a ih =>
    simpa only [pow_succ, ← mul_assoc] using mulX _ ih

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

open MvPolynomial in
theorem isCoordinate_of_normalDerivative {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin n) ℂ} (hQ : QuotientIsPolynomialRing n F)
    (D : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ))
    (hD : ∀ a, ∃ k : ℕ, D^[k] a = 0) {c : ℂ} (hc : c ≠ 0)
    (h : Ideal.Quotient.mk (Ideal.span {F}) (D F) =
         Ideal.Quotient.mk (Ideal.span {F}) (C c)) : IsCoordinate n F := by
  cases n with
  | zero => omega
  | succ m =>
    have hDF := normalDerivative_of_residue hQ D hD hc h
    apply isCoordinate_of_slice hQ (c⁻¹ • D)
    · intro a
      obtain ⟨k, hk⟩ := hD a
      exact ⟨k, (normalIterSmul D c⁻¹ a k).trans (by rw [hk, smul_zero])⟩
    · change c⁻¹ • D F = 1
      rw [hDF, Algebra.smul_def]
      change C c⁻¹ * C c = 1
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]

open MvPolynomial in
theorem normalNilpotent_of_generators {n : ℕ}
    (D : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ))
    (hX : ∀ i, ∃ k : ℕ, D^[k] (X i) = 0) :
    ∀ a, ∃ k : ℕ, D^[k] a = 0 := by
  intro a
  refine MvPolynomial.induction_on a ?_ ?_ ?_
  · intro c
    exact ⟨1, D.map_algebraMap c⟩
  · intro p q hp hq
    obtain ⟨i, hi⟩ := hp
    obtain ⟨j, hj⟩ := hq
    exact ⟨i+j, by
      rw [normalIterAdd, normalIterVanish D p (show i ≤ i+j by omega) hi,
        normalIterVanish D q (show j ≤ i+j by omega) hj, add_zero]⟩
  · intro p t hp
    obtain ⟨i, hi⟩ := hp
    obtain ⟨j, hj⟩ := hX t
    refine ⟨i+j, ?_⟩
    rw [normalIterTopMul D i j p (X t) (normalIterVanish D p (by omega) hi)
      (normalIterVanish D (X t) (by omega) hj), hi, mul_zero, zero_mul]

open MvPolynomial in
theorem isCoordinate_of_generatorCertificate {n : ℕ} (hn : 1 ≤ n)
    {F : MvPolynomial (Fin n) ℂ} (hQ : QuotientIsPolynomialRing n F)
    (D : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ))
    (hX : ∀ i, ∃ k : ℕ, D^[k] (X i) = 0) {c : ℂ} (hc : c ≠ 0)
    (h : Ideal.Quotient.mk (Ideal.span {F}) (D F) =
         Ideal.Quotient.mk (Ideal.span {F}) (C c)) : IsCoordinate n F :=
  isCoordinate_of_normalDerivative hn hQ D (normalNilpotent_of_generators D hX) hc h



end Problem
