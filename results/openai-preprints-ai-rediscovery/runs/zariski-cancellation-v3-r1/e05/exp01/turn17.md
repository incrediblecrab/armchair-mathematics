```lean
namespace SliceResidue

private theorem int_jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases hz : P = ⊥
  · subst P
    apply le_antisymm _ bot_le
    intro x hx
    have hu := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 3)
    change x = 0
    omega
  · have hm : P.IsMaximal := hP.isMaximal_of_ne_bot hz
    exact le_antisymm (sInf_le (show P ≤ P ∧ P.IsMaximal from ⟨le_rfl, hm⟩))
      (by exact?)

theorem finite_field_of_finite_type_int (K : Type) [Field K] [Algebra.FiniteType ℤ K] :
    Finite K := by
  letI : IsJacobsonRing ℤ := int_jacobson
  letI : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  have hn : ringChar K ≠ 0 := by
    intro hz
    haveI : CharP K 0 := hz ▸ ringChar.charP K
    haveI : CharZero K := CharP.charP_to_charZero K
    have hm : (Ideal.under ℤ (⊥ : Ideal K)).IsMaximal :=
      Ideal.IsMaximal.under ℤ ⊥
    have he : Ideal.under ℤ (⊥ : Ideal K) = ⊥ := by
      ext z
      change ((z : K) = 0) ↔ z = 0
      exact Int.cast_eq_zero
    rw [he] at hm
    exact Int.not_isField (Ring.isField_iff_maximal_bot.mpr hm)
  letI : NeZero (ringChar K) := ⟨hn⟩
  letI : Algebra (ZMod (ringChar K)) K := ZMod.algebra K _
  letI : Module.Finite (ZMod (ringChar K)) K :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  exact Module.finite_of_finite (ZMod (ringChar K))

theorem exists_finite_reduction (B : Type) [CommRing B] [Nontrivial B]
    [Algebra.FiniteType ℤ B] :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nonempty (B →+* K) := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal B
  letI := hI
  let K := B ⧸ I
  let fK : Field K := Ideal.Quotient.field I
  letI : Field K := fK
  have hft : Algebra.FiniteType ℤ K :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ I) (Ideal.Quotient.mkₐ_surjective ℤ I)
  have hfin : Finite K := @finite_field_of_finite_type_int K fK hft
  exact ⟨K, fK, hfin, ⟨Ideal.Quotient.mk I⟩⟩

theorem exists_odd_reduction (B : Subalgebra ℤ ℂ) (hB : B.FG) (hh : (2 : ℂ)⁻¹ ∈ B) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : B →+* K), (2 : K) ≠ 0 := by
  letI : Algebra.FiniteType ℤ B := B.fg_iff_finiteType.mp hB
  obtain ⟨K, fK, _, ⟨f⟩⟩ := exists_finite_reduction B
  refine ⟨K, fK, inferInstance, f, ?_⟩
  have he : (2 : B) * (⟨(2 : ℂ)⁻¹, hh⟩ : B) = 1 := by
    apply Subtype.ext
    change (2 : ℂ) * 2⁻¹ = 1
    norm_num
  have hf := congrArg f he
  rw [map_mul, map_ofNat, map_one] at hf
  intro hz
  simp [hz] at hf

end SliceResidue

namespace SliceSpread

open MvPolynomial

private noncomputable def pull {ι K : Type} [Field K]
    (F : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) (x : ι → K) (i : ι) : K :=
  aeval x (F (X i))

private theorem pull_eval {ι K : Type} [Field K]
    (F : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) (x : ι → K) (p : MvPolynomial ι K) :
    aeval (pull F x) p = aeval x (F p) := by
  have he : aeval (pull F x) = (aeval x).comp F := by
    apply MvPolynomial.algHom_ext
    intro i
    exact aeval_X _ _
  exact DFunLike.congr_fun he p

theorem uniform_of_translation_certificate {ι K : Type} [Field K] [Fintype K]
    [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (s : MvPolynomial ι K)
    (E : MvPolynomial (Option ι) K ≃ₐ[K] MvPolynomial (Option ι) K)
    (hfix : E (X none) = X none)
    (hmove : E (rename some s) = rename some s + X none) (c : K) :
    (∑ x : ι → K, if aeval x s = c then (1 : ℕ) else 0) =
      ∑ x : ι → K, if aeval x s = 0 then 1 else 0 := by
  classical
  let W := MvPolynomial (Option ι) K
  let ins (x : ι → K) (o : Option ι) : K := o.elim c x
  let L (F : W →ₐ[K] W) (x : ι → K) (i : ι) := pull F (ins x) (some i)
  have extend (F : W →ₐ[K] W) (hF : F (X none) = X none) (x : ι → K) :
      ins (L F x) = pull F (ins x) := by
    funext o
    cases o with
    | none =>
      change c = aeval (ins x) (F (X none))
      rw [hF, aeval_X]
      rfl
    | some i => rfl
  have inv (D : W ≃ₐ[K] W) (hD : D (X none) = X none) (x : ι → K) :
      L D.symm.toAlgHom (L D.toAlgHom x) = x := by
    funext i
    change aeval (ins (L D.toAlgHom x)) (D.symm (X (some i))) = x i
    rw [extend D.toAlgHom hD, pull_eval]
    change aeval (ins x) (D (D.symm (X (some i)))) = x i
    rw [D.apply_symm_apply, aeval_X]
    rfl
  have hfix' : E.symm (X none) = X none := by
    apply E.injective
    rw [E.apply_symm_apply, hfix]
  let b : (ι → K) ≃ (ι → K) :=
    ⟨L E.toAlgHom, L E.symm.toAlgHom, inv E hfix, inv E.symm hfix'⟩
  have ren (x : ι → K) : aeval (ins x) (rename some s) = aeval x s := by
    have he : (aeval (R := K) (ins x)).comp (rename (R := K) (some : ι → Option ι)) =
        aeval (R := K) x := by
      apply MvPolynomial.algHom_ext
      intro i
      change aeval (ins x) (rename some (X i : MvPolynomial ι K)) = aeval x (X i : MvPolynomial ι K)
      rw [rename_X, aeval_X, aeval_X]
      rfl
    exact DFunLike.congr_fun he s
  have move (x : ι → K) : aeval (b x) s = aeval x s + c := by
    calc
      _ = aeval (ins (L E.toAlgHom x)) (rename some s) := (ren _).symm
      _ = aeval x s + c := by
        rw [extend E.toAlgHom hfix, pull_eval]
        change aeval (ins x) (E (rename some s)) = _
        rw [hmove, map_add, ren, aeval_X]
        rfl
  calc
    _ = ∑ x : ι → K, if aeval (b x) s = c then 1 else 0 :=
      (Equiv.sum_comp b (fun x => if aeval x s = c then (1 : ℕ) else 0)).symm
    _ = _ := by simp only [move, add_eq_right]

end SliceSpread
```
