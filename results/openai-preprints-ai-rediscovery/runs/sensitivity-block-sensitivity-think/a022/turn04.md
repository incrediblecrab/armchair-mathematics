```lean
namespace ReturnShadows

def Returns {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (B : Finset I) (T : Finset (Finset I)) : Prop :=
  B ∈ T ∧ ∃ D : Finset I, B ⊆ D ∧ D ⊆ T.biUnion id ∧ f (flip x D) = f x

noncomputable def minimalSupports {I : Type} (f : (I → Bool) → Bool)
    (x : I → Bool) (rows : Finset (Finset I)) (B : Finset I) :
    Finset (Finset (Finset I)) :=
  rows.powerset.filter fun A => Returns f x B A ∧
    ∀ W ⊆ A, Returns f x B W → A.card ≤ W.card

private theorem extract_support {I : Type} (f : (I → Bool) → Bool)
    (x : I → Bool) (rows T : Finset (Finset I)) (B : Finset I)
    (hT : T ⊆ rows) (hr : Returns f x B T) :
    ∃ A ∈ minimalSupports f x rows B, A ⊆ T := by
  classical
  let H := T.powerset.filter (Returns f x B)
  have ne : H.Nonempty :=
    ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hr⟩⟩
  obtain ⟨A, ha, least⟩ := Finset.exists_min_image H (fun W => W.card) ne
  have hAT : A ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp ha).1
  refine ⟨A, ?_, hAT⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr (hAT.trans hT), (Finset.mem_filter.mp ha).2, ?_⟩
  intro W hw hwr
  exact least W (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hw.trans hAT), hwr⟩)

private theorem many_complete {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (T : Finset (Finset I))
    (hd : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) :
    ∃ D : Finset I, D ⊆ T.biUnion id ∧ f (flip x D) = f x ∧
      T.card - sensitivity f ≤ (T.filter fun B => B ⊆ D).card := by
  classical
  let U := T.biUnion id
  let choices := U.powerset.filter fun D => f (flip x D) = f x
  have e : flip x (∅ : Finset I) = x := by
    funext j
    simp [flip]
  have ne : choices.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), congrArg f e⟩⟩
  obtain ⟨D, hD, largest⟩ := Finset.exists_max_image choices (fun W => W.card) ne
  have sub : D ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
  have color : f (flip x D) = f x := (Finset.mem_filter.mp hD).2
  have holes : (U \ D).card ≤ sensitivity f := by
    calc
      _ ≤ sensitivityAt f (flip x D) := by
        unfold sensitivityAt
        apply Finset.card_le_card
        intro j hj
        obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have eq : flip (flip x D) {j} = flip x (insert j D) := by
          funext i
          by_cases h : i = j
          · subst i; simp [flip, hn]
          · simp [flip, h]
        rw [eq, color]
        intro same
        have inside : insert j D ⊆ U := by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact hu
          · exact sub hi
        have mem : insert j D ∈ choices :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr inside, same⟩
        have bad := largest _ mem
        change (insert j D).card ≤ D.card at bad
        rw [Finset.card_insert_of_notMem hn] at bad
        omega
      _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)
  let F := T.filter fun B => B ⊆ D
  have small : (T \ F).card ≤ (U \ D).card := by
    have miss (A : ↥(T \ F)) : ∃ j ∈ U \ D, j ∈ A.val := by
      obtain ⟨ht, hf⟩ := Finset.mem_sdiff.mp A.property
      have ex : ∃ j ∈ A.val, j ∉ D := by
        by_contra! h
        exact hf (Finset.mem_filter.mpr ⟨ht, fun j hj => h j hj⟩)
      obtain ⟨j, hj, hjd⟩ := ex
      exact ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨A.val, ht, hj⟩, hjd⟩, hj⟩
    choose p hp hpA using miss
    calc
      (T \ F).card = (T \ F).attach.card := by simp
      _ ≤ (U \ D).card := by
        refine Finset.card_le_card_of_injOn p (fun A _ => hp A) ?_
        intro A _ B _ he
        apply Subtype.ext
        by_contra hn
        have hsep := hd A.val (Finset.mem_sdiff.mp A.property).1
          B.val (Finset.mem_sdiff.mp B.property).1 hn
        exact Finset.disjoint_left.mp hsep (hpA A) (he.symm ▸ hpA B)
  have hFT : F ⊆ T := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset hFT] at small
  refine ⟨D, sub, color, ?_⟩
  change T.card - sensitivity f ≤ F.card
  omega

private theorem shadow_count {K : Type} (V A : Finset K) (k : ℕ) :
    ((V.powersetCard k).filter fun T => A ⊆ T).card ≤
      if A.card ≤ k then (V.card - A.card).choose (k - A.card) else 0 := by
  classical
  rcases ((V.powersetCard k).filter fun T => A ⊆ T).eq_empty_or_nonempty with h | ⟨W, hw⟩
  · rw [h]
    exact Nat.zero_le _
  obtain ⟨hwV, haw⟩ := Finset.mem_filter.mp hw
  obtain ⟨hwsub, hwsize⟩ := Finset.mem_powersetCard.mp hwV
  have haV := haw.trans hwsub
  have hak : A.card ≤ k := hwsize ▸ Finset.card_le_card haw
  rw [if_pos hak]
  calc
    _ ≤ ((V \ A).powersetCard (k - A.card)).card := by
      refine Finset.card_le_card_of_injOn (fun T => T \ A) ?_ ?_
      · intro T ht
        obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp ht
        obtain ⟨h₃, h₄⟩ := Finset.mem_powersetCard.mp h₁
        apply Finset.mem_powersetCard.mpr
        refine ⟨?_, by rw [Finset.card_sdiff_of_subset h₂, h₄]⟩
        intro i hi
        obtain ⟨hiT, hia⟩ := Finset.mem_sdiff.mp hi
        exact Finset.mem_sdiff.mpr ⟨h₃ hiT, hia⟩
      · intro T ht S hs he
        have haT : A ⊆ T := (Finset.mem_filter.mp ht).2
        have haS : A ⊆ S := (Finset.mem_filter.mp hs).2
        ext i
        by_cases hi : i ∈ A
        · simp [haT hi, haS hi]
        · have mem : i ∈ T \ A ↔ i ∈ S \ A := Finset.ext_iff.mp he i
          simpa [hi] using mem
    _ = _ := by rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset haV]

/-- Every sample of `k` disjoint rows contains a minimal return support for
at least `k - sensitivity f` distinct rows. Counting the samples gives a
constraint on the entire histogram of minimal support sizes. -/
theorem return_shadow_bound {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (rows : Finset (Finset I))
    (hd : ∀ A ∈ rows, ∀ B ∈ rows, A ≠ B → Disjoint A B) (k : ℕ) :
    (k - sensitivity f) * rows.card.choose k ≤
      ∑ B ∈ rows, ∑ A ∈ minimalSupports f x rows B,
        if A.card ≤ k then (rows.card - A.card).choose (k - A.card) else 0 := by
  classical
  let H := rows.powersetCard k
  let c (T A : Finset (Finset I)) : ℕ := if A ⊆ T then 1 else 0
  have point (T : Finset (Finset I)) (ht : T ∈ H) :
      k - sensitivity f ≤ ∑ B ∈ rows, ∑ A ∈ minimalSupports f x rows B, c T A := by
    obtain ⟨hT, hTk⟩ := Finset.mem_powersetCard.mp ht
    obtain ⟨D, hD, color, plenty⟩ := many_complete f x T
      (fun A ha B hb => hd A (hT ha) B (hT hb))
    let F := T.filter fun B => B ⊆ D
    have hFT : F ⊆ T := Finset.filter_subset _ _
    calc
      _ ≤ F.card := by simpa only [F, hTk] using plenty
      _ = ∑ _B ∈ F, (1 : ℕ) := by simp
      _ ≤ ∑ B ∈ F, ∑ A ∈ minimalSupports f x rows B, c T A := by
        apply Finset.sum_le_sum
        intro B hb
        obtain ⟨hbT, hbD⟩ := Finset.mem_filter.mp hb
        obtain ⟨A, ha, hat⟩ := extract_support f x rows T B hT ⟨hbT, D, hbD, hD, color⟩
        calc
          1 = c T A := by simp [c, hat]
          _ ≤ _ := Finset.single_le_sum (fun a _ => Nat.zero_le (c T a)) ha
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (hFT.trans hT) (fun _ _ _ => Nat.zero_le _)
  calc
    _ = ∑ _T ∈ H, (k - sensitivity f) := by
      simp [H, Finset.card_powersetCard, nsmul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ T ∈ H, ∑ B ∈ rows, ∑ A ∈ minimalSupports f x rows B, c T A :=
      Finset.sum_le_sum point
    _ = ∑ B ∈ rows, ∑ A ∈ minimalSupports f x rows B, ∑ T ∈ H, c T A := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro B _
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro B _
      apply Finset.sum_le_sum
      intro A _
      calc
        _ = ∑ _T ∈ H.filter (fun T => A ⊆ T), (1 : ℕ) := by
          simp only [Finset.sum_filter, c]
        _ = (H.filter fun T => A ⊆ T).card := by simp
        _ ≤ _ := shadow_count rows A k

end ReturnShadows
```
