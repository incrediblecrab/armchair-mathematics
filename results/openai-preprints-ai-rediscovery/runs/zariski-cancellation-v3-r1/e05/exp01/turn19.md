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
      Ideal.le_jacobson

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

private noncomputable def shift {A R S : Type} [CommRing A] [Algebra ℂ A]
    [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (e : Polynomial A ≃ₐ[ℂ] R) (j : R →ₐ[ℂ] S) (h : S) :
    R →ₐ[ℂ] S :=
  (Polynomial.eval₂AlgHom ((j.comp e.toAlgHom).comp Polynomial.CAlgHom)
    (j (e Polynomial.X) + h) (fun _ => Commute.all _ _)).comp e.symm.toAlgHom

private theorem cylinder_ext {A R S : Type} [CommRing A] [Algebra ℂ A]
    [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (e : Polynomial A ≃ₐ[ℂ] R) {f g : R →ₐ[ℂ] S}
    (hC : ∀ a, f (e (Polynomial.C a)) = g (e (Polynomial.C a)))
    (hX : f (e Polynomial.X) = g (e Polynomial.X)) : f = g := by
  have he : f.comp e.toAlgHom = g.comp e.toAlgHom := by
    apply Polynomial.algHom_ext'
    · exact AlgHom.ext hC
    · exact hX
  apply AlgHom.ext
  intro r
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using
    DFunLike.congr_fun he (e.symm r)

set_option maxHeartbeats 1600000 in
theorem cylinder_translation_certificate {ι A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial ι ℂ) :
    ∃ E : MvPolynomial (Option ι) ℂ ≃ₐ[ℂ] MvPolynomial (Option ι) ℂ,
      E (X none) = X none ∧
      E (rename some (e Polynomial.X)) = rename some (e Polynomial.X) + X none := by
  let R := MvPolynomial ι ℂ
  let W := MvPolynomial (Option ι) ℂ
  let j : R →ₐ[ℂ] W := rename some
  let T : W := X none
  let F (h : W) : W →ₐ[ℂ] W :=
    aeval fun o : Option ι => o.elim T (fun i => shift e j h (X i))
  have F0 (h : W) : F h T = T := MvPolynomial.aeval_X _ _
  have Fj (h : W) : (F h).comp j = shift e j h := by
    apply MvPolynomial.algHom_ext
    intro i
    change F h (rename some (X i)) = _
    rw [rename_X]
    exact MvPolynomial.aeval_X _ _
  have fixC (h : W) (a : A) :
      F h (j (e (Polynomial.C a))) = j (e (Polynomial.C a)) := by
    change ((F h).comp j) _ = _
    rw [Fj]
    simp [shift, Polynomial.eval₂AlgHom_apply]
  have moveX (h : W) : F h (j (e Polynomial.X)) = j (e Polynomial.X) + h := by
    change ((F h).comp j) _ = _
    rw [Fj]
    simp [shift, Polynomial.eval₂AlgHom_apply]
  have cancel (h k : W) (hh : F h k + h = 0) :
      (F h).comp (F k) = AlgHom.id ℂ W := by
    have hc : ((F h).comp (F k)).comp j = j := by
      apply cylinder_ext e
      · intro a
        change F h (F k (j (e (Polynomial.C a)))) = _
        rw [fixC, fixC]
      · change F h (F k (j (e Polynomial.X))) = _
        rw [moveX, map_add, moveX]
        linear_combination hh
    apply MvPolynomial.algHom_ext
    intro o
    cases o with
    | none =>
      change F h (F k T) = T
      rw [F0, F0]
    | some i =>
      have hi : F h (F k (j (X i))) = j (X i) := DFunLike.congr_fun hc (X i)
      have hj : j (X i) = X (some i) := rename_X some i
      rw [hj] at hi
      exact hi
  exact ⟨AlgEquiv.ofAlgHom (F T) (F (-T))
    (cancel T (-T) (by rw [map_neg, F0, neg_add_cancel]))
    (cancel (-T) T (by rw [F0, add_neg_cancel])), F0 T, moveX T⟩

private def Cert {κ R : Type} [CommRing R]
    (u v : κ → MvPolynomial κ R) (s t : MvPolynomial κ R) : Prop :=
  (∀ i, bind₁ u (v i) = X i) ∧ (∀ i, bind₁ v (u i) = X i) ∧
    bind₁ u t = t ∧ bind₁ u s = s + t

private theorem cert_iff {κ R : Type} [CommRing R] (s t : MvPolynomial κ R) :
    (∃ E : MvPolynomial κ R ≃ₐ[R] MvPolynomial κ R, E t = t ∧ E s = s + t) ↔
      ∃ u v, Cert u v s t := by
  constructor
  · rintro ⟨E, ht, hs⟩
    have he (D : MvPolynomial κ R ≃ₐ[R] MvPolynomial κ R) :
        bind₁ (fun i => D (X i)) = D.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro i
      exact MvPolynomial.aeval_X _ _
    refine ⟨fun i => E (X i), fun i => E.symm (X i), ?_⟩
    unfold Cert
    rw [he E, he E.symm]
    exact ⟨fun i => E.apply_symm_apply _, fun i => E.symm_apply_apply _, ht, hs⟩
  · rintro ⟨u, v, huv, hvu, ht, hs⟩
    have comp_id (a b : κ → MvPolynomial κ R) (hab : ∀ i, bind₁ a (b i) = X i) :
        (bind₁ a).comp (bind₁ b) = AlgHom.id R _ := by
      apply MvPolynomial.algHom_ext
      intro i
      change bind₁ a (bind₁ b (X i)) = X i
      rw [show bind₁ b (X i) = b i from MvPolynomial.aeval_X _ _, hab]
    exact ⟨AlgEquiv.ofAlgHom (bind₁ u) (bind₁ v) (comp_id u v huv) (comp_id v u hvu), ht, hs⟩

private theorem cert_map {κ R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {u v : κ → MvPolynomial κ R} {s t : MvPolynomial κ R} (h : Cert u v s t) :
    Cert (fun i => map f (u i)) (fun i => map f (v i)) (map f s) (map f t) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
  · simpa only [map_bind₁, map_X] using congrArg (map f) (h₁ i)
  · simpa only [map_bind₁, map_X] using congrArg (map f) (h₂ i)
  · simpa only [map_bind₁] using congrArg (map f) h₃
  · simpa only [map_bind₁, map_add] using congrArg (map f) h₄

private theorem cert_reflect {κ R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) {u v : κ → MvPolynomial κ R} {s t : MvPolynomial κ R}
    (h : Cert (fun i => map f (u i)) (fun i => map f (v i)) (map f s) (map f t)) :
    Cert u v s t := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have hi := MvPolynomial.map_injective (σ := κ) f hf
  refine ⟨fun i => hi ?_, fun i => hi ?_, hi ?_, hi ?_⟩
  · simpa only [map_bind₁, map_X] using h₁ i
  · simpa only [map_bind₁, map_X] using h₂ i
  · simpa only [map_bind₁] using h₃
  · simpa only [map_bind₁, map_add] using h₄

private theorem finite_coeff_model {ι J : Type} [Fintype J]
    (p : J → MvPolynomial ι ℂ) (extra : Finset ℂ) :
    ∃ B : Subalgebra ℤ ℂ, B.FG ∧ (∀ a ∈ extra, a ∈ B) ∧
      ∃ q : J → MvPolynomial ι B, ∀ j, map B.val.toRingHom (q j) = p j := by
  classical
  let D := extra ∪ Finset.univ.biUnion (fun j => (p j).coeffs)
  let B := Algebra.adjoin ℤ (↑D : Set ℂ)
  have inc (a : ℂ) (ha : a ∈ D) : a ∈ B := Algebra.subset_adjoin ha
  have lift (j : J) : p j ∈ Set.range (map (σ := ι) B.val.toRingHom) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    exact ⟨⟨a, inc a (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, ha⟩))⟩, rfl⟩
  choose q hq using lift
  exact ⟨B, ⟨D, rfl⟩, fun a ha => inc a (Finset.mem_union_left _ ha), q, hq⟩

private theorem map_some {ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (p : MvPolynomial ι R) :
    map f (rename some p) = rename some (map f p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [rename_C, map_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, rename_X, map_X, hp]

theorem cylinder_translation_spreads {ι A : Type} [Fintype ι] [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial ι ℂ) (extra : Finset ℂ) :
    ∃ B : Subalgebra ℤ ℂ, B.FG ∧ (∀ a ∈ extra, a ∈ B) ∧ (2 : ℂ)⁻¹ ∈ B ∧
      ∃ p : MvPolynomial ι B, map B.val.toRingHom p = e Polynomial.X ∧
        ∀ (K : Type) [CommRing K] (f : B →+* K),
          ∃ E : MvPolynomial (Option ι) K ≃ₐ[K] MvPolynomial (Option ι) K,
            E (X none) = X none ∧
            E (rename some (map f p)) = rename some (map f p) + X none := by
  classical
  let s := e Polynomial.X
  obtain ⟨u, v, huv⟩ := (cert_iff (rename some s) (X none)).mp
    (cylinder_translation_certificate e)
  let D := insert (2 : ℂ)⁻¹ (extra ∪ s.coeffs)
  let a : Option ι ⊕ Option ι → MvPolynomial (Option ι) ℂ := Sum.elim u v
  obtain ⟨B, hB, hD, b, hb⟩ := finite_coeff_model a D
  have hmem : s ∈ Set.range (map (σ := ι) B.val.toRingHom) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    exact ⟨⟨c, hD c (Finset.mem_insert_of_mem (Finset.mem_union_right _ hc))⟩, rfl⟩
  obtain ⟨p, hp⟩ := hmem
  let U (i : Option ι) := b (.inl i)
  let V (i : Option ι) := b (.inr i)
  have hu : (fun i => map B.val.toRingHom (U i)) = u := funext fun i => hb (.inl i)
  have hv : (fun i => map B.val.toRingHom (V i)) = v := funext fun i => hb (.inr i)
  have hm : Cert U V (rename some p) (X none) := by
    apply cert_reflect B.val.toRingHom Subtype.val_injective
    rw [hu, hv, map_some, hp, map_X]
    exact huv
  refine ⟨B, hB, fun c hc => hD c (Finset.mem_insert_of_mem (Finset.mem_union_left _ hc)),
    hD _ (Finset.mem_insert_self _ _), p, hp, ?_⟩
  intro K _ f
  apply (cert_iff _ _).mpr
  refine ⟨fun i => map f (U i), fun i => map f (V i), ?_⟩
  simpa only [map_some, map_X] using cert_map f hm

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

theorem cylinder_uniform_spread {ι A : Type} [Fintype ι] [DecidableEq ι]
    [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial ι ℂ) (extra : Finset ℂ) :
    ∃ B : Subalgebra ℤ ℂ, B.FG ∧ (∀ a ∈ extra, a ∈ B) ∧ (2 : ℂ)⁻¹ ∈ B ∧
      ∃ p : MvPolynomial ι B, map B.val.toRingHom p = e Polynomial.X ∧
        (∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : B →+* K), (2 : K) ≠ 0) ∧
        ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (f : B →+* K) (c : K),
          (∑ x : ι → K, if aeval x (map f p) = c then (1 : ℕ) else 0) =
            ∑ x : ι → K, if aeval x (map f p) = 0 then 1 else 0 := by
  obtain ⟨B, hB, he, hh, p, hp, hcert⟩ := cylinder_translation_spreads e extra
  refine ⟨B, hB, he, hh, p, hp, SliceResidue.exists_odd_reduction B hB hh, ?_⟩
  intro K _ _ _ f c
  obtain ⟨E, hfix, hmove⟩ := hcert K f
  exact uniform_of_translation_certificate (map f p) E hfix hmove c

end SliceSpread
```
