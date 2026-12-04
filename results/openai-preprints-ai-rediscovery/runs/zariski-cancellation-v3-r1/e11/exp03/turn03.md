```lean
namespace TorusReduction
open MvPolynomial

theorem lift_family {ι σ : Type} [Fintype ι] (f : ι → MvPolynomial σ ℂ) :
    ∃ B : Subalgebra ℤ ℂ, Algebra.FiniteType ℤ B ∧
      ∃ g : ι → MvPolynomial σ B, ∀ i, map B.val.toRingHom (g i) = f i := by
  classical
  let S := Finset.univ.biUnion (fun i => (f i).coeffs)
  let B := Algebra.adjoin ℤ (S : Set ℂ)
  have hfg : B.FG := ⟨S, rfl⟩
  have hft : Algebra.FiniteType ℤ B := by exact?
  refine ⟨B, hft, ?_⟩
  have hr (i : ι) : f i ∈ Set.range (map (σ := σ) B.val.toRingHom) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    have hcS : c ∈ S := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩
    exact ⟨⟨c, Algebra.subset_adjoin hcS⟩, rfl⟩
  exact Classical.skolem.mp hr

theorem map_subst {R S α β : Type} [CommRing R] [CommRing S] (h : R →+* S)
    (u : α → MvPolynomial β R) (p : MvPolynomial α R) :
    map h (aeval u p) = aeval (fun i => map h (u i)) (map h p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

#check Ideal.exists_maximal
#check Algebra.FiniteType.trans
#check Subalgebra.fg_iff_finiteType
#find (Ideal.under _ _).IsMaximal
#find _ → (Ideal.under _ _).IsMaximal
#find IsField _ → Algebra.IsIntegral _ _
#find Algebra.IsIntegral ℤ _
#find Finite (ℤ ⧸ _)
#find Module.Finite (_ ⧸ _) (_ ⧸ _)

theorem finite_residue (B : Type) [CommRing B] [Nontrivial B] [Algebra.FiniteType ℤ B] :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), Nonempty (B →+* K) := by
  classical
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  letI := hm
  letI := Ideal.Quotient.field m
  letI : Algebra.FiniteType ℤ (B ⧸ m) := Algebra.FiniteType.trans ℤ B _
  haveI : Finite (B ⧸ m) := by exact?
  exact ⟨B ⧸ m, inferInstance, Fintype.ofFinite _, ⟨Ideal.Quotient.mk m⟩⟩

end TorusReduction
```
