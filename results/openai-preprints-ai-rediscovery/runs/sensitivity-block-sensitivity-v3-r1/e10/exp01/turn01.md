```lean
namespace LoadRepair

variable {I K : Type} [Fintype K]

noncomputable def load (W : K → Finset I) (i : I) : ℕ :=
  ∑ k, if i ∈ W k then 1 else 0

def cost (W : K → Finset I) : ℕ := ∑ k, (W k).card

structure Feasible (f : (I → Bool) → Bool) (D : ℕ)
    (x : I → Bool) (W : K → Finset I) : Prop where
  base : f x = false
  hit : ∀ k, f (flip x (W k)) = true
  cap : ∀ i, load W i ≤ D

def Floor (f : (I → Bool) → Bool) (D N : ℕ) (K : Type) [Fintype K] : Prop :=
  ∀ y (V : K → Finset I), Feasible f D y V → N ≤ cost V

def Lost (f : (I → Bool) → Bool) (y : I → Bool) (B : Finset I) : Prop :=
  ¬ ∃ A ⊆ B, f (flip y A) = true

noncomputable def losses (f : (I → Bool) → Bool) (y : I → Bool)
    (W : K → Finset I) : ℕ :=
  ∑ k, if Lost f y (W k) then 1 else 0

private theorem remove_donor (x : I → Bool) (B : Finset I) (i : I)
    [DecidableEq I] (hi : i ∈ B) :
    flip (flip x {i}) (B.erase i) = flip x B := by
  funext j
  by_cases h : j = i
  · subst j; simp [flip, hi]
  · simp [flip, h]

private theorem add_recipient (x : I → Bool) (B : Finset I) (i : I)
    [DecidableEq I] (hi : i ∉ B) :
    flip (flip x {i}) (insert i B) = flip x B := by
  funext j
  by_cases h : j = i
  · subst j; simp [flip, hi]
  · simp [flip, h]

theorem complete_losses (f : (I → Bool) → Bool) (D : ℕ)
    (x : I → Bool) (W : K → Finset I) (pack : Feasible f D x W)
    (floor : Floor f D (cost W) K) (i : I) (neutral : f (flip x {i}) = false) :
    load W i ≤ losses f (flip x {i}) W := by
  classical
  let y := flip x {i}
  by_contra! short
  change losses f y W < load W i at short
  have repair (k : K) : ∃ A : Finset I,
      f (flip y A) = true ∧
      (∀ j, j ≠ i → j ∈ A → j ∈ W k) ∧
      (i ∈ A → Lost f y (W k)) ∧
      A.card + (if i ∈ W k then 1 else 0) ≤
        (W k).card + (if Lost f y (W k) then 1 else 0) := by
    by_cases hd : i ∈ W k
    · refine ⟨(W k).erase i, ?_, fun _ _ h => Finset.mem_of_mem_erase h, ?_, ?_⟩
      · change f (flip (flip x {i}) ((W k).erase i)) = true
        rw [remove_donor x (W k) i hd, pack.hit]
      · intro h
        exact (Finset.notMem_erase i (W k) h).elim
      · rw [if_pos hd, Finset.card_erase_add_one hd]
        omega
    by_cases hl : Lost f y (W k)
    · refine ⟨insert i (W k), ?_, ?_, fun _ => hl, ?_⟩
      · change f (flip (flip x {i}) (insert i (W k))) = true
        rw [add_recipient x (W k) i hd, pack.hit]
      · intro j hji hj
        exact (Finset.mem_insert.mp hj).resolve_left hji
      · simp [hd, hl]
    · obtain ⟨A, hA, hit⟩ := Classical.not_not.mp (show ¬ ¬ _ from hl)
      refine ⟨A, hit, fun _ _ hj => hA hj, fun hi => (hd (hA hi)).elim, ?_⟩
      simpa [hd, hl] using Finset.card_le_card hA
  choose V hit outside placed sizes using repair
  have cap (j : I) : load V j ≤ D := by
    by_cases h : j = i
    · subst j
      refine le_trans (b := losses f y W) ?_ (short.le.trans (pack.cap i))
      unfold load losses
      apply Finset.sum_le_sum
      intro k _
      by_cases hv : i ∈ V k
      · simp [hv, placed k hv]
      · simp [hv]
    · refine le_trans (b := load W j) ?_ (pack.cap j)
      unfold load
      apply Finset.sum_le_sum
      intro k _
      by_cases hv : j ∈ V k
      · simp [hv, outside k j h hv]
      · simp [hv]
  have low := floor y V ⟨neutral, hit, cap⟩
  have balance := Finset.sum_le_sum (s := (Finset.univ : Finset K))
    (fun k _ => sizes k)
  simp only [Finset.sum_add_distrib] at balance
  change cost V + load W i ≤ cost W + losses f y W at balance
  omega

end LoadRepair
```
