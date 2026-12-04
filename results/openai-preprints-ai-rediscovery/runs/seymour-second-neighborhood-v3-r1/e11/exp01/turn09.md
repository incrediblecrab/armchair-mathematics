```lean
namespace PairRepairCore

open _root_.Problem.Problem
open _root_.Problem.Problem.PrivateCut

variable {V : Type} [DecidableEq V]

private theorem union_mono (N : V → Finset V) {A T : Finset V} (h : T ⊆ A) :
    T.biUnion N ⊆ A.biUnion N := by
  intro j hj
  obtain ⟨k, hk, hkj⟩ := Finset.mem_biUnion.mp hj
  exact Finset.mem_biUnion.mpr ⟨k, h hk, hkj⟩

theorem deficient_core (N : V → Finset V) (w : V → ℚ) (hw : ∀ i, 0 < w i)
    (S : Finset V) (deficit : (S.biUnion N).sum w < S.sum w) :
    ∃ (A : Finset V) (ρ : ℚ), A.Nonempty ∧ A ⊆ S ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      (A.biUnion N).sum w = ρ * A.sum w ∧
      ∀ T ⊆ A, ((A.biUnion N) \ (T.biUnion N)).sum w ≤ ρ * (A \ T).sum w := by
  classical
  have pos (X : Finset V) (hx : X.Nonempty) : 0 < X.sum w := by
    obtain ⟨i, hi⟩ := hx
    exact Finset.sum_pos' (fun j _ => (hw j).le) ⟨i, hi, hw i⟩
  have hS : S.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he] at deficit
  let choices := S.powerset.filter Finset.Nonempty
  have memC (X : Finset V) : X ∈ choices ↔ X ⊆ S ∧ X.Nonempty := by simp [choices]
  let ratio (X : Finset V) : ℚ := (X.biUnion N).sum w / X.sum w
  have hsC : S ∈ choices := (memC S).mpr ⟨fun _ h => h, hS⟩
  obtain ⟨A, haC, hmin⟩ := Finset.exists_min_image choices ratio ⟨S, hsC⟩
  obtain ⟨haS, ha⟩ := (memC A).mp haC
  have hApos := pos A ha
  have eqA : (A.biUnion N).sum w = ratio A * A.sum w :=
    ((eq_div_iff hApos.ne').mp rfl).symm
  have rhoNonneg : 0 ≤ ratio A :=
    div_nonneg (Finset.sum_nonneg fun j _ => (hw j).le) hApos.le
  have rhoLt : ratio A < 1 := by
    apply (hmin S hsC).trans_lt
    apply (div_lt_iff₀ (pos S hS)).mpr
    simpa using deficit
  refine ⟨A, ratio A, ha, haS, rhoNonneg, rhoLt, eqA, ?_⟩
  intro T hT
  have low : ratio A * T.sum w ≤ (T.biUnion N).sum w := by
    by_cases ht : T.Nonempty
    · exact (le_div_iff₀ (pos T ht)).mp
        (hmin T ((memC T).mpr ⟨hT.trans haS, ht⟩))
    · have he := Finset.not_nonempty_iff_eq_empty.mp ht
      simp [he]
  have eN : ((A.biUnion N) \ (T.biUnion N)).sum w + (T.biUnion N).sum w =
      (A.biUnion N).sum w := Finset.sum_sdiff (union_mono N hT)
  have eA : (A \ T).sum w + T.sum w = A.sum w := Finset.sum_sdiff hT
  rw [← eA, mul_add] at eqA
  linarith only [eN, eqA, low]

variable [Fintype V]

theorem tail_core (r : V → V → Prop) (w : V → ℚ) (hw : ∀ i, 0 < w i)
    (d : V) (S : Finset V)
    (deficit : (S.biUnion fun a => firstNeighbors r a \ firstNeighbors r d).sum w < S.sum w) :
    ∃ (A : Finset V) (ρ : ℚ), A.Nonempty ∧ A ⊆ S ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (i : V), r i d → ∀ T ⊆ A,
        (∀ a ∈ T, firstNeighbors r a ⊆ cover r (firstNeighbors r i)) →
        ((A.biUnion (firstNeighbors r)) \ cover r (firstNeighbors r i)).sum w ≤
          ρ * (A \ T).sum w := by
  let F := firstNeighbors r
  let N := fun a => F a \ F d
  obtain ⟨A, ρ, hA, hs, hρ, hρ', _, hcut⟩ := deficient_core N w hw S deficit
  refine ⟨A, ρ, hA, hs, hρ, hρ', ?_⟩
  intro i hid T ht hseen
  have hreach : F d ⊆ cover r (firstNeighbors r i) := by
    intro j hj
    apply Finset.mem_union.mpr
    right
    exact Finset.mem_biUnion.mpr ⟨d, by simpa [firstNeighbors] using hid, hj⟩
  have sub : (A.biUnion F) \ cover r (firstNeighbors r i) ⊆
      (A.biUnion N) \ (T.biUnion N) := by
    intro j hj
    obtain ⟨hfan, hno⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨a, ha, haj⟩ := Finset.mem_biUnion.mp hfan
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
      ⟨a, ha, Finset.mem_sdiff.mpr ⟨haj, fun h => hno (hreach h)⟩⟩, ?_⟩
    intro hit
    obtain ⟨k, hk, hkj⟩ := Finset.mem_biUnion.mp hit
    exact hno (hseen k hk (Finset.mem_sdiff.mp hkj).1)
  exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => (hw j).le)).trans
    (hcut T ht)

/-- For a predecessor seeing all but one core head directly, even that last
head's full outgoing set costs strictly less in novel targets than its weight. -/
theorem one_unseen (r : V → V → Prop) (w : V → ℚ) (hw : ∀ i, 0 < w i)
    (d : V) (S : Finset V)
    (deficit : (S.biUnion fun a => firstNeighbors r a \ firstNeighbors r d).sum w < S.sum w) :
    ∃ A : Finset V, A.Nonempty ∧ A ⊆ S ∧
      ∀ s ∈ A, ∀ i, r i d → (∀ a ∈ A.erase s, r i a) →
        (firstNeighbors r s \ cover r (firstNeighbors r i)).sum w < w s := by
  obtain ⟨A, ρ, ha, hs, _, hρ, cut⟩ := tail_core r w hw d S deficit
  refine ⟨A, ha, hs, ?_⟩
  intro s hsa i hid hsee
  have H := cut i hid (A.erase s) (Finset.erase_subset _ _) (by
    intro a ha' j hj
    apply Finset.mem_union.mpr
    right
    exact Finset.mem_biUnion.mpr ⟨a, by simpa [firstNeighbors] using hsee a ha', hj⟩)
  have he : A \ A.erase s = {s} := by
    ext x
    by_cases h : x = s
    · subst x
      simp [hsa]
    · simp [h]
  rw [he, Finset.sum_singleton] at H
  have sub : firstNeighbors r s \ cover r (firstNeighbors r i) ⊆
      A.biUnion (firstNeighbors r) \ cover r (firstNeighbors r i) := by
    intro j hj
    obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hj
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨s, hsa, h₁⟩, h₂⟩
  calc
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => (hw j).le)
    _ ≤ ρ * w s := H
    _ < w s := by simpa using mul_lt_mul_of_pos_right hρ (hw s)

end PairRepairCore
```
