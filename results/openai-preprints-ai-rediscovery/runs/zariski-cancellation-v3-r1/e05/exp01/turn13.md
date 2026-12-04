```lean
namespace SliceSpread

open MvPolynomial

def TransCert {ι R : Type} [CommRing R]
    (u v : ι → MvPolynomial ι R) (s t : MvPolynomial ι R) : Prop :=
  (∀ i, bind₁ u (v i) = X i) ∧ (∀ i, bind₁ v (u i) = X i) ∧
    bind₁ u t = t ∧ bind₁ u s = s + t

theorem cert_of_equiv {ι R : Type} [CommRing R]
    (E : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) (s t : MvPolynomial ι R)
    (ht : E t = t) (hs : E s = s + t) :
    TransCert (fun i => E (X i)) (fun i => E.symm (X i)) s t := by
  have he (D : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) :
      bind₁ (fun i => D (X i)) = D.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    exact MvPolynomial.aeval_X _ _
  unfold TransCert
  rw [he E, he E.symm]
  exact ⟨fun i => E.apply_symm_apply _, fun i => E.symm_apply_apply _, ht, hs⟩

theorem cert_map {ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {u v : ι → MvPolynomial ι R} {s t : MvPolynomial ι R}
    (h : TransCert u v s t) :
    TransCert (fun i => map f (u i)) (fun i => map f (v i)) (map f s) (map f t) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
  · simpa only [map_bind₁, map_X] using congrArg (map f) (h₁ i)
  · simpa only [map_bind₁, map_X] using congrArg (map f) (h₂ i)
  · simpa only [map_bind₁] using congrArg (map f) h₃
  · simpa only [map_bind₁, map_add] using congrArg (map f) h₄

theorem cert_reflect {ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) {u v : ι → MvPolynomial ι R} {s t : MvPolynomial ι R}
    (h : TransCert (fun i => map f (u i)) (fun i => map f (v i)) (map f s) (map f t)) :
    TransCert u v s t := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have hi := MvPolynomial.map_injective (σ := ι) f hf
  refine ⟨fun i => hi ?_, fun i => hi ?_, hi ?_, hi ?_⟩
  · simpa only [map_bind₁, map_X] using h₁ i
  · simpa only [map_bind₁, map_X] using h₂ i
  · simpa only [map_bind₁] using h₃
  · simpa only [map_bind₁, map_add] using h₄

theorem finite_coeff_model {ι J : Type} [Fintype J]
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

theorem spread_translation {ι : Type} [Fintype ι]
    {u v : ι → MvPolynomial ι ℂ} {s t : MvPolynomial ι ℂ}
    (h : TransCert u v s t) (extra : Finset ℂ) :
    ∃ B : Subalgebra ℤ ℂ, B.FG ∧ (∀ a ∈ extra, a ∈ B) ∧
      ∃ (U V : ι → MvPolynomial ι B) (S T : MvPolynomial ι B),
        TransCert U V S T ∧ map B.val.toRingHom S = s ∧ map B.val.toRingHom T = t := by
  let p : (ι ⊕ ι) ⊕ Bool → MvPolynomial ι ℂ :=
    Sum.elim (Sum.elim u v) (fun b => cond b t s)
  obtain ⟨B, hB, he, q, hq⟩ := finite_coeff_model p extra
  let U (i : ι) := q (.inl (.inl i))
  let V (i : ι) := q (.inl (.inr i))
  let S := q (.inr false)
  let T := q (.inr true)
  have hu : (fun i => map B.val.toRingHom (U i)) = u :=
    funext fun i => hq (.inl (.inl i))
  have hv : (fun i => map B.val.toRingHom (V i)) = v :=
    funext fun i => hq (.inl (.inr i))
  have hs : map B.val.toRingHom S = s := hq (.inr false)
  have ht : map B.val.toRingHom T = t := hq (.inr true)
  refine ⟨B, hB, he, U, V, S, T, cert_reflect B.val.toRingHom Subtype.val_injective ?_, hs, ht⟩
  rw [hu, hv, hs, ht]
  exact h

end SliceSpread

#find (Ideal.comap _ _).IsMaximal ∧ _
#find _ ∧ (Ideal.comap _ _).IsMaximal
#find RingHom.IsIntegral (Ideal.quotientMap _ _ _)
#find Algebra.IsIntegral _ (_ ⧸ _)
#find Module.Finite _ (_ ⧸ _)
#find IsField _ → RingHom.IsIntegral _
#find IsField _ → IsIntegral _ _
```
