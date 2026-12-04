```lean
namespace PairRepairDeletion

open _root_.Problem.Problem
open _root_.Problem.Problem.PrivateCut

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def row (r : V → V → Prop) (w : V → ℚ) (i : V) : ℚ :=
  (firstNeighbors r i).sum w - (secondNeighbors r i).sum w

/-- After deleting `D`, the profit from taking all surviving outneighbors of `i`
as the replacement's outgoing set. This also makes sense for a deleted `i`. -/
noncomputable def pruned (r : V → V → Prop) (D : Finset V) (w : V → ℚ) (i : V) : ℚ :=
  let O := firstNeighbors r i \ D
  2 * O.sum w - (cover r O \ D).sum w

noncomputable def lostLive (r : V → V → Prop) (D : Finset V) (i : V) : Finset V :=
  (cover r (firstNeighbors r i) \ D) \ (cover r (firstNeighbors r i \ D) \ D)

theorem cover_full {r : V → V → Prop} (hr : IsOriented r) (i : V) :
    cover r (firstNeighbors r i) = firstNeighbors r i ∪ secondNeighbors r i := by
  classical
  ext j
  simp only [cover, firstNeighbors, secondNeighbors, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨k, hik, hkj⟩)
    · exact Or.inl h
    · by_cases h : r i j
      · exact Or.inl h
      · exact Or.inr ⟨fun he => hr.asymmetric hik (he ▸ hkj), h, k, hik, hkj⟩
  · rintro (h | ⟨_, _, hp⟩)
    · exact Or.inl h
    · exact Or.inr hp

theorem row_profit {r : V → V → Prop} (hr : IsOriented r) (w : V → ℚ) (i : V) :
    row r w i = 2 * (firstNeighbors r i).sum w - (cover r (firstNeighbors r i)).sum w := by
  classical
  have hd : Disjoint (firstNeighbors r i) (secondNeighbors r i) := by
    rw [Finset.disjoint_left]
    intro j hf hs
    simp only [firstNeighbors, secondNeighbors, Finset.mem_filter, Finset.mem_univ,
      true_and] at hf hs
    exact hs.2.1 hf
  rw [row, cover_full hr, Finset.sum_union hd]
  ring

theorem cover_mono (r : V → V → Prop) {A B : Finset V} (h : A ⊆ B) :
    cover r A ⊆ cover r B := by
  classical
  intro j hj
  simp only [cover, Finset.mem_union, Finset.mem_biUnion] at hj ⊢
  rcases hj with hj | ⟨i, hi, hij⟩
  · exact Or.inl (h hj)
  · exact Or.inr ⟨i, h hi, hij⟩

private theorem split_sum (A D : Finset V) (w : V → ℚ) :
    (A \ D).sum w + (A ∩ D).sum w = A.sum w := by
  classical
  have hd : Disjoint (A \ D) (A ∩ D) := by
    rw [Finset.disjoint_left]
    intro j h₁ h₂
    exact (Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).2
  have he : (A \ D) ∪ (A ∩ D) = A := by
    ext j
    by_cases hj : j ∈ D <;> simp [hj]
  rw [← Finset.sum_union hd, he]

theorem recompute {r : V → V → Prop} (hr : IsOriented r)
    (D : Finset V) (w : V → ℚ) (i : V) :
    pruned r D w i =
      row r w i - (2 * (firstNeighbors r i ∩ D).sum w -
        (cover r (firstNeighbors r i) ∩ D).sum w) + (lostLive r D i).sum w := by
  classical
  let F := firstNeighbors r i
  let R := cover r F
  let C := cover r (F \ D)
  have hc : C ⊆ R := cover_mono r (Finset.sdiff_subset ..)
  have hs : C \ D ⊆ R \ D := by
    intro j hj
    obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hj
    exact Finset.mem_sdiff.mpr ⟨hc h₁, h₂⟩
  have hL : ((R \ D) \ (C \ D)).sum w + (C \ D).sum w = (R \ D).sum w :=
    Finset.sum_sdiff hs
  rw [row_profit hr]
  change 2 * (F \ D).sum w - (C \ D).sum w =
    2 * F.sum w - R.sum w - (2 * (F ∩ D).sum w - (R ∩ D).sum w) +
      ((R \ D) \ (C \ D)).sum w
  linarith only [hL, split_sum F D w, split_sum R D w]

/-- If every proposed target was reached before deletion, every new exterior
cost is paid for by a second neighbor already credited in `recompute`. -/
theorem cost_le_loss (r : V → V → Prop) (D O : Finset V) (w : V → ℚ)
    (hw : ∀ j, 0 ≤ w j) (i : V) (hd : Disjoint O D)
    (reach : O ⊆ cover r (firstNeighbors r i)) :
    (O \ cover r (firstNeighbors r i \ D)).sum w ≤ (lostLive r D i).sum w := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hw j)
  intro j hj
  obtain ⟨ho, hn⟩ := Finset.mem_sdiff.mp hj
  exact Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨reach ho, fun h => Finset.disjoint_left.mp hd ho h⟩,
      fun h => hn (Finset.mem_sdiff.mp h).1⟩

theorem no_deleted_successor {r : V → V → Prop} (hr : IsOriented r)
    (D : Finset V) (w : V → ℚ) (i : V) (hd : Disjoint (firstNeighbors r i) D) :
    pruned r D w i = row r w i + (cover r (firstNeighbors r i) ∩ D).sum w := by
  classical
  have he : firstNeighbors r i \ D = firstNeighbors r i := by
    ext j
    simp only [Finset.mem_sdiff]
    exact ⟨And.left, fun h => ⟨h, fun h' => Finset.disjoint_left.mp hd h h'⟩⟩
  rw [pruned, he, row_profit hr]
  linarith only [split_sum (cover r (firstNeighbors r i)) D w]

theorem pair_has_profitable_outgoing {r : V → V → Prop} (hr : IsOriented r)
    (w : V → ℚ) (hw : ∀ j, 0 ≤ w j) (strict : ∀ i, 0 < row r w i) (u v : V) :
    ∃ s ∈ ({u,v} : Finset V), Disjoint (firstNeighbors r s) {u,v} ∧
      row r w s ≤ pruned r {u,v} w s ∧ 0 < pruned r {u,v} w s := by
  classical
  obtain ⟨s, hs, hd⟩ : ∃ s ∈ ({u,v} : Finset V), Disjoint (firstNeighbors r s) {u,v} := by
    by_cases huv : r u v
    · refine ⟨v, by simp, ?_⟩
      rw [Finset.disjoint_left]
      intro j hj hpair
      have h := (show r v j by simpa [firstNeighbors] using hj)
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hpair :
        j = u ∨ j = v) with rfl | rfl
      · exact hr.asymmetric huv h
      · exact hr.loopless _ h
    · refine ⟨u, by simp, ?_⟩
      rw [Finset.disjoint_left]
      intro j hj hpair
      have h := (show r u j by simpa [firstNeighbors] using hj)
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hpair :
        j = u ∨ j = v) with rfl | rfl
      · exact hr.loopless _ h
      · exact huv h
  have hle : row r w s ≤ pruned r {u,v} w s := by
    rw [no_deleted_successor hr _ _ _ hd]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hw j)
  exact ⟨s, hs, hd, hle, (strict s).trans_le hle⟩

end PairRepairDeletion
```
