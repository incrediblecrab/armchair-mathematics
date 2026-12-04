```lean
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
  refine ⟨_, _, ?_⟩
  simpa only [map_some, map_X] using cert_map f hm

end SliceSpread
```
