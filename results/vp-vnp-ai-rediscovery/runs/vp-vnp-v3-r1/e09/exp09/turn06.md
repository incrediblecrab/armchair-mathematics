```lean
open Set Topology

section
variable {X : Type} [TopologicalSpace X] {x : X} {Z s t : Set X}

def strataRel (x : X) (Z s : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ Z, y ∈ U → (y ∈ s ↔ x ∈ s)

theorem strataRelOpen (hx : IsGenericPoint x Z) (hs : IsOpen s) :
    strataRel x Z s := by
  by_cases h : x ∈ s
  · exact ⟨s, hs, h, fun _ _ hy => iff_of_true hy h⟩
  · refine ⟨univ, isOpen_univ, mem_univ _, fun y hy _ => iff_of_false ?_ h⟩
    exact fun hys => h ((hx.mem_open_set_iff hs).mpr ⟨y, hy, hys⟩)

theorem strataRelCompl (hs : strataRel x Z s) : strataRel x Z sᶜ := by
  obtain ⟨U, hU, hx, h⟩ := hs
  exact ⟨U, hU, hx, fun y hy hyU => not_congr (h y hy hyU)⟩

theorem strataRelUnion (hs : strataRel x Z s) (ht : strataRel x Z t) :
    strataRel x Z (s ∪ t) := by
  obtain ⟨U, hU, hx, hu⟩ := hs
  obtain ⟨V, hV, hx', hv⟩ := ht
  exact ⟨U ∩ V, hU.inter hV, ⟨hx, hx'⟩,
    fun y hy h => or_congr (hu y hy h.1) (hv y hy h.2)⟩

theorem strataRelInter (hs : strataRel x Z s) (ht : strataRel x Z t) :
    strataRel x Z (s ∩ t) := by
  obtain ⟨U, hU, hx, hu⟩ := hs
  obtain ⟨V, hV, hx', hv⟩ := ht
  exact ⟨U ∩ V, hU.inter hV, ⟨hx, hx'⟩,
    fun y hy h => and_congr (hu y hy h.1) (hv y hy h.2)⟩

theorem strataRelConstructible (hx : IsGenericPoint x Z) (hs : IsConstructible s) :
    strataRel x Z s := by
  let B : BooleanSubalgebra (Set X) :=
    { carrier := {t | strataRel x Z t}
      supClosed' := by intros; apply strataRelUnion <;> assumption
      infClosed' := by intros; apply strataRelInter <;> assumption
      compl_mem' := fun ha => strataRelCompl ha
      bot_mem' := strataRelOpen hx isOpen_empty }
  have hB : BooleanSubalgebra.closure {U : Set X | IsOpen U ∧ IsRetrocompact U} ≤ B :=
    BooleanSubalgebra.closure_le.mpr fun _ hU => strataRelOpen hx hU.1
  exact hB hs

theorem strataCommonOpen {ι : Type} (L : ι → Set X) (hx : IsGenericPoint x Z)
    (hL : ∀ i, IsConstructible (L i)) (T : Finset ι) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ i ∈ T, ∀ y ∈ Z, y ∈ U → (y ∈ L i ↔ x ∈ L i) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨univ, isOpen_univ, mem_univ _, by simp⟩
  | @insert i T _ ih =>
    obtain ⟨U, hU, hxU, hu⟩ := ih
    obtain ⟨V, hV, hxV, hv⟩ := strataRelConstructible hx (hL i)
    refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, ?_⟩
    intro j hj y hy hUV
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hv y hy hUV.2
    · exact hu j hj y hy hUV.1
end

theorem strata_basic_layouts {A ι : Type} [CommRing A] [Fintype ι]
    {B : ι → Type} [∀ i, CommRing (B i)] (φ : ∀ i, A →+* B i)
    (hφ : ∀ i, (φ i).FinitePresentation) (x : PrimeSpectrum A) :
    ∃ d : A, x ∈ PrimeSpectrum.basicOpen d ∧
      ∀ i y, y ∈ closure ({x} : Set (PrimeSpectrum A)) → y ∈ PrimeSpectrum.basicOpen d →
        (y ∈ range (PrimeSpectrum.comap (φ i)) ↔ x ∈ range (PrimeSpectrum.comap (φ i))) := by
  have hx : IsGenericPoint x (closure {x}) := rfl
  obtain ⟨U, hU, hxU, h⟩ := strataCommonOpen _ hx
    (fun i => PrimeSpectrum.isConstructible_range_comap (hφ i)) Finset.univ
  obtain ⟨_, ⟨d, rfl⟩, hxd, hdU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hxU hU
  exact ⟨d, hxd, fun i y hy hyd => h i (Finset.mem_univ _) y hy (hdU hyd)⟩

section
variable {k K L σ : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
variable [IsAlgClosed K] [Finite σ]
#find MvPolynomial.zeroLocus _ _ = ∅ ↔ _
#find (MvPolynomial.zeroLocus _ _).Nonempty ↔ _
#check MvPolynomial.vanishingIdeal_empty
#check MvPolynomial.mem_zeroLocus_iff
#check Ideal.radical_eq_top
#check Ideal.ResidueField.map
#find _ →+* Ideal.ResidueField _
#find _ →ₐ[_] Ideal.ResidueField _
#check IsFractionRing.lift
#check Ideal.Quotient.lift
#check MvPolynomial.aeval_map_algebraMap
#check MvPolynomial.eval₂Hom_map
#check MvPolynomial.eval₂_map
#check PrimeSpectrum.asIdeal_comap
#check RingHom.ker_comp_of_injective
#check NoetherianSpace.induction_on_closed
#check NoetherianSpace.induction_on_irreducible_closed
#find ∃ (_ : Finset (Set _)), _ ∧ _ = ⋃₀ _
#find ∃ x, IsGenericPoint x _
end

open scoped TensorProduct in
section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
#find _ ≃o PrimeSpectrum (_ ⊗[_] _)
#find PrimeSpectrum (_ ⊗[_] _) ≃o _
#find _ ≃ₜ PrimeSpectrum (_ ⊗[_] _)
#find PrimeSpectrum (_ ⊗[_] _) ≃ₜ _
#find Nontrivial (_ ⊗[_] _) ↔ _
end
```
