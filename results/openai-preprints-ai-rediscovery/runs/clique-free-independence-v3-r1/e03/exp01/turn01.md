```lean
theorem thinning_select_features {V ι : Type*} [DecidableEq V]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset ι) (W : Finset V) (T : ι → Finset V) (a : ι → ℝ)
    (hT : ∀ i ∈ I, T i ⊆ W) :
    ∃ S ⊆ W, (∑ i ∈ I, a i * p ^ (T i).card) ≤
      ∑ i ∈ I, if T i ⊆ S then a i else 0 := by
  classical
  induction W using Finset.induction_on generalizing T a with
  | empty =>
    refine ⟨∅, fun _ h => h, le_of_eq (Finset.sum_congr rfl ?_)⟩
    intro i hi
    have he : T i = ∅ := le_antisymm (hT i hi) (Finset.empty_subset _)
    simp [he]
  | @insert x W hxW ih =>
    let w : ι → ℝ := fun i => if x ∈ T i then p * a i else a i
    have ht : ∀ i ∈ I, (T i).erase x ⊆ W := by
      intro i hi y hy
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hy
      exact (Finset.mem_insert.mp (hT i hi hmem)).resolve_left hne
    obtain ⟨S, hS, hval⟩ := ih (fun i => (T i).erase x) w ht
    have herase (i : ι) (h : x ∉ T i) : (T i).erase x = T i := by
      ext y
      by_cases e : y = x <;> simp [e, h]
    have hleft : (∑ i ∈ I, a i * p ^ (T i).card) =
        ∑ i ∈ I, w i * p ^ ((T i).erase x).card := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : x ∈ T i
      · have hc : ((T i).erase x).card + 1 = (T i).card :=
          Finset.card_erase_add_one h
        rw [← hc, pow_succ]
        simp only [w, if_pos h]
        ring
      · simp [w, h, herase i h]
    let A (U : Finset V) : ℝ := ∑ i ∈ I, if T i ⊆ U then a i else 0
    have hright : (∑ i ∈ I, if (T i).erase x ⊆ S then w i else 0) =
        (1 - p) * A S + p * A (insert x S) := by
      simp only [A, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hins : T i ⊆ insert x S ↔ (T i).erase x ⊆ S := by
        constructor
        · intro h y hy
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hy
          exact (Finset.mem_insert.mp (h hmem)).resolve_left hne
        · intro h y hy
          by_cases e : y = x
          · simp [e]
          · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨e, hy⟩))
      by_cases h : x ∈ T i
      · have hn : ¬ T i ⊆ S := fun hs => hxW (hS (hs h))
        by_cases b : (T i).erase x ⊆ S <;> simp [w, h, hn, hins, b]
      · by_cases b : T i ⊆ S <;> simp [w, h, hins, herase i h, b] <;> ring
    have hm : (∑ i ∈ I, a i * p ^ (T i).card) ≤
        (1 - p) * A S + p * A (insert x S) :=
      hleft.le.trans (hval.trans hright.le)
    by_cases h : A S ≤ A (insert x S)
    · have hb : (1 - p) * A S + p * A (insert x S) ≤ A (insert x S) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr h)]
      refine ⟨insert x S, ?_, hm.trans hb⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with e | hy
      · simp [e]
      · exact Finset.mem_insert_of_mem (hS hy)
    · have h' : A (insert x S) ≤ A S := le_of_lt (lt_of_not_ge h)
      have hb : (1 - p) * A S + p * A (insert x S) ≤ A S := by
        nlinarith only [mul_nonneg hp0 (sub_nonneg.mpr h')]
      refine ⟨S, ?_, hm.trans hb⟩
      intro y hy
      exact Finset.mem_insert_of_mem (hS hy)
```
