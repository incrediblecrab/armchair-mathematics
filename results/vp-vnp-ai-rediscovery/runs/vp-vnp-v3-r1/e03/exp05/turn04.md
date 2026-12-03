```lean
namespace PathBudget

noncomputable def parameters {K : Type} [Field K] {s : ℕ} (c : Fin s → K) :
    MvPolynomial (Fin s) ℤ →+* K := eval₂Hom (Int.castRingHom K) c

def Point {s : ℕ} (S : Set (MvPolynomial (Fin s) ℤ)) (K : Type) [Field K] : Prop :=
  ∃ c : Fin s → K, ∀ q ∈ S, parameters c q = 0

theorem rational_unit {s : ℕ} (S : Set (MvPolynomial (Fin s) ℤ))
    (h : ¬ Point S (AlgebraicClosure ℚ)) :
    1 ∈ (Ideal.span S).map (map (Int.castRingHom ℚ)) := by
  classical
  let I := (Ideal.span S).map (map (Int.castRingHom ℚ))
  have hempty : zeroLocus (AlgebraicClosure ℚ) I = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply h
    refine ⟨x, fun q hq => ?_⟩
    have hz := mem_zeroLocus_iff.mp hx _ (Ideal.mem_map_of_mem _
      (Ideal.subset_span hq))
    have conv (f : MvPolynomial (Fin s) ℤ) :
        aeval x (map (Int.castRingHom ℚ) f) = parameters x f := by
      induction f using MvPolynomial.induction_on <;> simp_all [parameters]
    exact (conv q).symm.trans hz
  have hr : 1 ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure ℚ), hempty]
    simp [vanishingIdeal]
  obtain ⟨n, hn⟩ := hr
  simpa [I] using hn

theorem exists_certificate {s : ℕ} (S : Set (MvPolynomial (Fin s) ℤ))
    (h : ¬ Point S (AlgebraicClosure ℚ)) :
    ∃ D : ℤ, D ≠ 0 ∧ C D ∈ Ideal.span S := by
  let A := MvPolynomial (Fin s) ℤ
  let B := MvPolynomial (Fin s) ℚ
  let M : Submonoid A := (nonZeroDivisors ℤ).map C
  letI : IsLocalization M B := MvPolynomial.isLocalization (nonZeroDivisors ℤ) ℚ
  have hu : (1 : B) ∈ (Ideal.span S).map (algebraMap A B) := rational_unit S h
  obtain ⟨⟨a, b⟩, hab⟩ := (IsLocalization.mem_map_algebraMap_iff M B).mp hu
  rw [one_mul] at hab
  have hi : Function.Injective (algebraMap A B) := by
    change Function.Injective (MvPolynomial.map (Int.castRingHom ℚ) (σ := Fin s))
    first | exact MvPolynomial.map_injective _ Int.cast_injective
          | exact MvPolynomial.map_injective Int.cast_injective
  obtain ⟨D, hD, hDb⟩ := b.property
  exact ⟨D, mem_nonZeroDivisors_iff_ne_zero.mp hD, hDb ▸ hi hab ▸ a.property⟩

theorem integral_reduction (A : Type) [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.IsIntegral ℤ A] (p : ℕ) [Fact p.Prime] :
    Nonempty (A →+* AlgebraicClosure (ZMod p)) := by
  classical
  let f := Int.castRingHom (ZMod p)
  let P := RingHom.ker f
  have hsurj : Function.Surjective f := ZMod.intCast_surjective
  have hmax : P.IsMaximal := RingHom.ker_isMaximal_of_surjective f hsurj
  letI : P.IsMaximal := hmax
  have hbot : (⊥ : Ideal A).under ℤ ≤ P := by
    intro z hz
    change (z : A) = 0 at hz
    simpa [Int.cast_eq_zero.mp hz]
  obtain ⟨Q, _, hQ, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal A) hbot
  letI : Q.IsPrime := hQ
  let J := Q.under ℤ
  have hJ : J = P := he
  letI : J.IsMaximal := hJ ▸ hmax
  letI : Field (ℤ ⧸ J) := Ideal.Quotient.field J
  let g : ℤ ⧸ J →+* ZMod p := Ideal.Quotient.lift J f (by
    intro z hz
    exact hJ ▸ hz)
  letI : Algebra (ℤ ⧸ J) (AlgebraicClosure (ZMod p)) :=
    ((algebraMap (ZMod p) _).comp g).toAlgebra
  let φ : (A ⧸ Q) →ₐ[ℤ ⧸ J] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  exact ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q)⟩

end PathBudget

#check IsLocalization.lift_injective
#check IsLocalization.lift_injective_iff
#check IsLocalization.lift_eq
#check IsLocalization.mk'_spec
#check IsLocalization.lift_mk'
#check IsLocalization.mk'_eq_div
#check IsLocalization.exist_integer_multiples
#check IsLocalization.Away.mk'
#check IsLocalization.Away.lift_injective
#check IsIntegralClosure.isLocalization
#check MvPolynomial.map_injective
#check RingHom.ker_isMaximal_of_surjective
#check RingHom.ker_isMaximal
#check ZMod.intCast_surjective
#check ZMod.intCast_zmod_eq_zero_iff_dvd
#check CharP.cast_eq_zero_iff
#check Finset.dvd_prod_of_mem
#check IsLocalization.lift
#check Algebra.algebraMapSubmonoid
#check IsLocalization.IsInteger
```
