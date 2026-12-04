```lean
namespace AscentConsequences

def CollapseAscends : Prop :=
  ∀ {K L : Type} [Field K] [Field L] [Algebra K L], VP K = VNP K → VP L = VNP L

theorem strict_descends (up : CollapseAscends) {K L : Type}
    [Field K] [Field L] [Algebra K L] (hL : VP L ⊂ VNP L) : VP K ⊂ VNP K := by
  refine ⟨vp_subset_vnp K, fun hrev => ?_⟩
  have he : VP L = VNP L := up (K := K) (L := L)
    (Set.Subset.antisymm (vp_subset_vnp K) hrev)
  exact hL.2 he.ge

theorem P_iff_strict_some_extension (up : CollapseAscends) :
    P ↔ ∀ (K : Type) [Field K],
      ∃ (L : Type) (_ : Field L) (_ : Algebra K L), VP L ⊂ VNP L := by
  constructor
  · intro h K _
    exact ⟨K, inferInstance, inferInstance, h K⟩
  · intro h K _
    obtain ⟨L, iL, iKL, hs⟩ := h K
    letI : Field L := iL
    letI : Algebra K L := iKL
    exact strict_descends up (K := K) (L := L) hs

theorem P_iff_strict_algClosed (up : CollapseAscends) :
    P ↔ ∀ (F : Type) [Field F] [IsAlgClosed F], VP F ⊂ VNP F := by
  constructor
  · intro h F _ _
    exact h F
  · intro h K _
    exact strict_descends up (K := K) (L := AlgebraicClosure K) (h (AlgebraicClosure K))

theorem notP_iff_algClosed_collapse (up : CollapseAscends) :
    ¬ P ↔ ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F), VP F = VNP F := by
  constructor
  · intro hn
    obtain ⟨K, iK, he⟩ := notP_iff_field_eq.mp hn
    letI : Field K := iK
    exact ⟨AlgebraicClosure K, inferInstance, inferInstance,
      up (K := K) (L := AlgebraicClosure K) he⟩
  · rintro ⟨F, iF, _, he⟩
    exact notP_iff_field_eq.mpr ⟨F, iF, he⟩

end AscentConsequences
```
