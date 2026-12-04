```lean
namespace LockedEdgeCut

variable {I : Type} [DecidableEq I]

inductive Asc (A : Finset I → Prop) : Finset I → Finset I → Prop where
  | stop {U : Finset I} (h : A U) : Asc A U U
  | step {U V : Finset I} (i : I) (hi : i ∉ U) (h : A U)
      (tail : Asc A (insert i U) V) : Asc A U V

variable {A : Finset I → Prop} {B S T U V : Finset I}

private theorem firstVertex (p : Asc A U V) : A U := by
  cases p with
  | stop h => exact h
  | step _ _ h _ => exact h

private theorem lastVertex (p : Asc A U V) : A V := by
  induction p with
  | stop h => exact h
  | step _ _ _ _ ih => exact ih

private theorem contained (p : Asc A U V) : U ⊆ V := by
  induction p with
  | stop _ => exact Finset.Subset.rfl
  | step _ _ _ _ ih =>
    intro z hz
    exact ih (Finset.mem_insert_of_mem hz)

private theorem weaken {Q : Finset I → Prop} (h : ∀ D, A D → Q D)
    (p : Asc A U V) : Asc Q U V := by
  induction p with
  | stop a => exact .stop (h _ a)
  | step i hi a _ ih => exact .step i hi (h _ a) ih

private theorem snoc (p : Asc A U V) (i : I) :
    i ∉ V → A (insert i V) → Asc A U (insert i V) := by
  induction p with
  | stop h =>
    intro hi a
    exact .step i hi h (.stop a)
  | step j hj h _ ih =>
    intro hi a
    exact .step j hj h (ih hi a)

/-- The failed square has one axis in `T`. Its other edge lies on an
ascending `A`-path from `B` to `S`, not just somewhere in the cube. -/
def Cross (A : Finset I → Prop) (B S T : Finset I) : Prop :=
  ∃ (D : Finset I) (i j : I),
    i ∈ T ∧ i ≠ j ∧ i ∉ D ∧ j ∉ D ∧
    Asc A B D ∧ Asc A (insert j D) S ∧
    A (insert i D) ∧ ¬ A (insert j (insert i D))

private theorem slide {i : I} (hiT : i ∈ T) (p : Asc A U V) :
    ¬ Cross A B V T → Asc A B U → A (insert i U) →
      Asc A (insert i U) (insert i V) := by
  classical
  induction p with
  | stop _ =>
    intro _ _ ai
    exact .stop ai
  | @step U V j hj hu tail ih =>
    intro nf before ai
    have inc := contained tail
    by_cases already : i ∈ U
    · have atEnd : i ∈ V := inc (Finset.mem_insert_of_mem already)
      rw [Finset.insert_eq_of_mem already, Finset.insert_eq_of_mem atEnd]
      exact .step j hj hu tail
    by_cases eq : i = j
    · subst j
      have atEnd : i ∈ V := inc (Finset.mem_insert_self _ _)
      rw [Finset.insert_eq_of_mem atEnd]
      exact tail
    have joined : A (insert j (insert i U)) := by
      by_contra bad
      exact nf ⟨U, i, j, hiT, eq, already, hj, before, tail, ai, bad⟩
    have comm : insert i (insert j U) = insert j (insert i U) :=
      Finset.insert_comm _ _ _
    have next : Asc A (insert i (insert j U)) (insert i V) :=
      ih nf (snoc before j hj (firstVertex tail)) (comm.symm ▸ joined)
    rw [comm] at next
    exact .step j (fun h =>
      (Finset.mem_insert.mp h).elim (fun e => eq e.symm) hj) ai next

private theorem trapped (nf : ¬ Cross A B S T)
    (wall : ∀ i ∈ T, A (insert i S) → i ∈ S) (p : Asc A U V) :
    V ⊆ T → Asc A B U → Asc A U S → V ⊆ S := by
  induction p with
  | stop _ =>
    intro _ _ toS
    exact contained toS
  | @step U V i hi hu tail ih =>
    intro vT before toS
    have iT : i ∈ T := vT (contained tail (Finset.mem_insert_self _ _))
    have moved := slide iT toS nf before (firstVertex tail)
    have iS := wall i iT (lastVertex moved)
    rw [Finset.insert_eq_of_mem iS] at moved
    exact ih vT (snoc before i hi (firstVertex tail)) moved

/-- Starting at a sensitive `k`-edge, there is a common cut for all
ascending paths that unlock `k`, unless they exhibit a localized failed
square. The cut consists of actual repairs at one opposite-color input;
deleting `k` uses one additional sensitive direction there. -/
theorem repair_cut_or_crossed_square [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (c : Bool)
    (B : Finset I) (k : I)
    (hB : f (flip x B) = c) (hk : f (flip x (insert k B)) ≠ c) :
    let A : Finset I → Prop := fun D => f (flip x D) = c
    ∃ S H : Finset I,
      Asc (fun D => A D ∧ ¬ A (insert k D)) B S ∧ k ∉ S ∧
      (∀ i, i ∈ H ↔ i ∉ S ∧ A (insert i S)) ∧
      (∀ i ∈ H, A (insert i (insert k S))) ∧
      H.card + 1 ≤ sensitivityAt f (flip x (insert k S)) ∧
      ∀ T : Finset I, Asc A B T → ¬ (T ⊆ S) →
        (∃ i ∈ H, i ∈ T) ∨ Cross A B S T := by
  classical
  let A : Finset I → Prop := fun D => f (flip x D) = c
  let L : Finset I → Prop := fun D => A D ∧ ¬ A (insert k D)
  have root : L B := ⟨hB, hk⟩
  let F := Finset.univ.filter (fun D : Finset I => Asc L B D)
  have memF (D : Finset I) : D ∈ F ↔ Asc L B D := by simp [F]
  have ne : F.Nonempty := ⟨B, (memF B).2 (.stop root)⟩
  obtain ⟨S, hs, biggest⟩ := F.exists_max_image (fun D => D.card) ne
  have spine := (memF S).1 hs
  have path : Asc A B S := weaken (fun D (h : L D) => h.1) spine
  have locked : L S := lastVertex spine
  have ks : k ∉ S := by
    intro h
    apply locked.2
    simpa only [Finset.insert_eq_of_mem h] using locked.1
  let H := Finset.univ.filter (fun i : I => i ∉ S ∧ A (insert i S))
  have memH (i : I) : i ∈ H ↔ i ∉ S ∧ A (insert i S) := by simp [H]
  have kh : k ∉ H := fun h => locked.2 ((memH k).1 h).2
  have repairs (i : I) (hi : i ∈ H) : A (insert i (insert k S)) := by
    obtain ⟨outside, ai⟩ := (memH i).1 hi
    by_contra bad
    have stillLocked : L (insert i S) := by
      refine ⟨ai, ?_⟩
      rwa [Finset.insert_comm k i S]
    have cand := (memF _).2 (snoc spine i outside stillLocked)
    have le : (insert i S).card ≤ S.card := biggest _ cand
    have lt : S.card < (insert i S).card := by simp [outside]
    exact (not_lt_of_ge le) lt
  have toggles (D : Finset I) (i : I) (hi : i ∉ D) :
      flip (flip x D) {i} = flip x (insert i D) ∧
      flip (flip x (insert i D)) {i} = flip x D := by
    constructor <;> funext j <;> by_cases e : j = i <;> simp [flip, e, hi]
  have star : insert k H ⊆ Finset.univ.filter
      (fun i => f (flip (flip x (insert k S)) {i}) ≠ f (flip x (insert k S))) := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hit : f (flip (flip x (insert k S)) {i}) = c := by
      rcases Finset.mem_insert.mp hi with e | m
      · subst i
        rw [(toggles S k ks).2]
        exact locked.1
      · have hik : i ≠ k := fun e => kh (e ▸ m)
        have fresh : i ∉ insert k S := by simp [hik, ((memH i).1 m).1]
        rw [(toggles (insert k S) i fresh).1]
        exact repairs i m
    exact fun same => locked.2 (same.symm.trans hit)
  refine ⟨S, H, spine, ks, memH, repairs, ?_, ?_⟩
  · simpa [sensitivityAt, kh] using Finset.card_le_card star
  · intro T p leaves
    by_cases bad : Cross A B S T
    · exact Or.inr bad
    · left
      by_contra misses
      have wall (i : I) (hi : i ∈ T) (ai : A (insert i S)) : i ∈ S := by
        by_contra outside
        exact misses ⟨i, (memH i).2 ⟨outside, ai⟩, hi⟩
      exact leaves (trapped bad wall p Finset.Subset.rfl (.stop hB) path)

end LockedEdgeCut
```
