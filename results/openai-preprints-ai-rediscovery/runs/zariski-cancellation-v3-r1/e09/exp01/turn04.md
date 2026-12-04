```lean
namespace FilteredDivision

theorem adjoin_of_filtered_representatives
    {A : Type} [CommRing A] [Algebra ℂ A]
    (B : Subalgebra ℂ A) (f : A) (d : A → ℕ)
    (hf : 0 < d f)
    (hmul : ∀ q : A, q ≠ 0 → d (f * q) = d f + d q)
    (hsub : ∀ a b : A, d (a - b) ≤ max (d a) (d b))
    (hrep : ∀ a : A, ∃ b ∈ B, d b ≤ d a ∧ f ∣ a - b) :
    B ⊔ Algebra.adjoin ℂ {f} = ⊤ := by
  let S := B ⊔ Algebra.adjoin ℂ {f}
  have hfS : f ∈ S := (show Algebra.adjoin ℂ {f} ≤ S from le_sup_right)
    (Algebra.subset_adjoin (Set.mem_singleton f))
  have aux (k : ℕ) : ∀ a : A, d a = k → a ∈ S := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a ha
      obtain ⟨b, hb, hba, q, he⟩ := hrep a
      have hbS : b ∈ S := (show B ≤ S from le_sup_left) hb
      by_cases hq : q = 0
      · subst q
        have hab : a = b := sub_eq_zero.mp (by simpa using he)
        exact hab ▸ hbS
      have hle := hsub a b
      rw [he, hmul q hq, max_eq_left hba] at hle
      have hqS := ih (d q) (by omega) q rfl
      rw [show a = b + f * q by linear_combination he]
      exact S.add_mem hbS (S.mul_mem hfS hqS)
  exact top_unique fun a _ => aux (d a) a rfl

theorem residue_representatives {A : Type} [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (f : A) (hm : (Ideal.span {f}).IsMaximal) :
    ∀ a : A, ∃ c : ℂ, f ∣ a - algebraMap ℂ A c := by
  let I : Ideal A := Ideal.span {f}
  letI : I.IsMaximal := hm
  letI := Ideal.Quotient.field I
  letI : Algebra.FiniteType ℂ (A ⧸ I) := by infer_instance
  letI := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ I)
  have hs := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := A ⧸ I)).2
  intro a
  obtain ⟨c, hc⟩ := hs (Ideal.Quotient.mk I a)
  refine ⟨c, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  rw [map_sub, sub_eq_zero]
  exact hc.symm

theorem nonscalar {A : Type} [CommRing A] [Algebra ℂ A] {f : A}
    (hf : f ≠ 0) (hu : ¬ IsUnit f) (c : ℂ) : algebraMap ℂ A c ≠ f := by
  rintro rfl
  by_cases hc : c = 0
  · simp [hc] at hf
  · exact hu ((isUnit_iff_ne_zero.mpr hc).map (algebraMap ℂ A))

theorem filtered_surjective {A : Type} [CommRing A] [Algebra ℂ A]
    {ι : Type} (F : A →ₐ[ℂ] MvPolynomial ι ℂ) (hF : Function.Injective F)
    (f : A) (hf : f ≠ 0) (hu : ¬ IsUnit f)
    (hrep : ∀ a : A, ∃ c : ℂ, f ∣ a - algebraMap ℂ A c) :
    Function.Surjective (Polynomial.aeval (R := ℂ) f) := by
  let d := fun a : A => (F a).totalDegree
  have hn {a : A} (h : a ≠ 0) : F a ≠ 0 := fun he => h (hF (he.trans F.map_zero.symm))
  have hpos : 0 < d f := by
    by_contra! h
    change (F f).totalDegree ≤ 0 at h
    have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    exact nonscalar hf hu _ (hF ((F.commutes _).trans he.symm))
  have hg := adjoin_of_filtered_representatives (⊥ : Subalgebra ℂ A) f d hpos
    (by intro q hq; simpa [d] using
          MvPolynomial.totalDegree_mul_of_isDomain (hn hf) (hn hq))
    (by intro a b; simpa [d] using MvPolynomial.totalDegree_sub (F a) (F b))
    (by
      intro a
      obtain ⟨c, hc⟩ := hrep a
      refine ⟨algebraMap ℂ A c, (⊥ : Subalgebra ℂ A).algebraMap_mem c, ?_, hc⟩
      simp [d, F.commutes, MvPolynomial.algebraMap_eq])
  rw [bot_sup_eq, Algebra.adjoin_singleton_eq_range_aeval] at hg
  intro a
  change a ∈ (Polynomial.aeval (R := ℂ) f).range
  rw [hg] <;> trivial

theorem nonunit_trans {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] {f : A}
    (hf : f ≠ 0) (hu : ¬ IsUnit f) : Transcendental ℂ f := by
  intro ha
  have hi : IsIntegral ℂ f := by
    first | exact ha.isIntegral | exact isAlgebraic_iff_isIntegral.mp ha | exact?
  let z : integralClosure ℂ A := ⟨f, hi⟩
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := ℂ) (K := integralClosure ℂ A)).2 z
  exact nonscalar hf hu c (congrArg Subtype.val hc)

theorem dim_one {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) : ringKrullDim A = 1 := by
  letI := Algebra.FiniteType.isNoetherianRing ℂ A
  have h := e.toRingEquiv.ringKrullDim
  rw [Polynomial.ringKrullDim_of_isNoetherianRing,
      MvPolynomial.ringKrullDim_of_isNoetherianRing] at h
  have he : ringKrullDim A + 1 = 2 := by simpa using h
  cases hd : ringKrullDim A with
  | bot => simp [hd] at he
  | coe x =>
    cases x using ENat.recTopCoe with
    | top =>
      rw [hd] at he
      have hh : (⊤ : ℕ∞) + 1 = 2 := WithBot.coe_injective he
      change (⊤ : ℕ∞) + 1 = ↑(2 : ℕ) at hh
      simpa using hh
    | coe n =>
      rw [hd] at he
      have hh : (↑(n + 1) : ℕ∞) = ↑(2 : ℕ) := WithBot.coe_injective he
      have hnat : n + 1 = 2 := by exact_mod_cast hh
      obtain rfl : n = 1 := by omega
      rfl

theorem nonunit_of_dim_one {A : Type} [CommRing A] [IsDomain A]
    (hd : ringKrullDim A = 1) : ∃ a : A, a ≠ 0 ∧ ¬ IsUnit a := by
  classical
  by_contra! h
  have hF : IsField A := by
    constructor
    · exact exists_pair_ne A
    · exact mul_comm
    · intro a ha
      first
      | exact (h a ha).exists_right_inv
      | obtain ⟨u, rfl⟩ := h a ha
        exact ⟨↑u⁻¹, u.mul_inv⟩
  have hzero := ringKrullDim_eq_zero_of_isField hF
  rw [hd] at hzero
  norm_num at hzero

theorem prime_of_cylinder {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
    {a : A} (ha : a ≠ 0) (hu : ¬ IsUnit a) : ∃ f : A, Prime f := by
  have hC : Polynomial.C a ≠ 0 := fun h =>
    ha (Polynomial.C_injective (h.trans Polynomial.C.map_zero.symm))
  have hne : e (Polynomial.C a) ≠ 0 := fun h => hC (e.injective (h.trans e.map_zero.symm))
  have hnu : ¬ IsUnit (e (Polynomial.C a)) := by
    intro h
    apply hu
    apply Polynomial.isUnit_C.mp
    simpa using h.map e.symm.toRingHom
  obtain ⟨p, hp, hdiv⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne
  have hdvd : e.symm p ∣ Polynomial.C a := by
    simpa using map_dvd e.symm.toRingHom hdiv
  have hd : (e.symm p).natDegree = 0 := Nat.eq_zero_of_le_zero (by
    simpa using Polynomial.natDegree_le_of_dvd hdvd hC)
  obtain ⟨f, hf⟩ := Polynomial.natDegree_eq_zero.mp hd
  refine ⟨f, Polynomial.prime_C_iff.mp ?_⟩
  rw [hf]
  exact (MulEquiv.prime_iff e.symm).2 hp.prime

theorem cancellation_one (A : Type) [CommRing A] [Algebra ℂ A]
    (hft : Algebra.FiniteType ℂ A)
    (h : Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (1 + 1)) ℂ)) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) := by
  obtain ⟨e⟩ := h
  let F : A →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := e.toAlgHom.comp Polynomial.CAlgHom
  have hF : Function.Injective F := e.injective.comp Polynomial.C_injective
  letI : IsDomain A := hF.isDomain F
  have hd := dim_one e
  obtain ⟨a, ha, hu⟩ := nonunit_of_dim_one hd
  obtain ⟨f, hp⟩ := prime_of_cylinder e ha hu
  have hle : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr (by simp [hd])
  have hm := Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hle (Ideal.span {f})
    (by simpa using hp.ne_zero) ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
  have hs := filtered_surjective F hF f hp.ne_zero hp.not_unit (residue_representatives f hm)
  have hi := transcendental_iff_injective.mp (nonunit_trans hp.ne_zero hp.not_unit)
  exact ⟨(AlgEquiv.ofBijective (Polynomial.aeval f) ⟨hi, hs⟩).symm.trans
    (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm⟩

end FilteredDivision
```
