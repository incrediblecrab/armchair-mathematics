```lean
noncomputable def flowBall {V : Type} [Fintype V] (r : V → V → Prop) (v : V) :
    Finset V := by
  classical
  exact insert v (firstNeighbors r v ∪ secondNeighbors r v)

def ballSecond {V : Type} (r : V → V → Prop) (K : Finset V) (i z : V) : Prop :=
  z ≠ i ∧ ¬ r i z ∧ ∃ j ∈ K, r i j ∧ r j z

open Classical in
theorem flowBall_zero_extension {V : Type} [Fintype V] (r : V → V → Prop) (v : V)
    (y : V → ℕ) (f : V → V → ℕ)
    (hlocal : ∀ z ∈ flowBall r v,
      (∑ i ∈ flowBall r v, if r i z then y i else 0) ≤
      ∑ i ∈ flowBall r v, if ballSecond r (flowBall r v) i z then y i else 0)
    (hrow : ∀ a ∈ firstNeighbors r v, (∑ b ∈ secondNeighbors r v, f a b) ≤ y a)
    (hcol : ∀ b ∈ secondNeighbors r v, y b ≤ ∑ a ∈ firstNeighbors r v, f a b)
    (hsupp : ∀ a ∈ firstNeighbors r v, ∀ b ∈ secondNeighbors r v, f a b ≠ 0 → r a b)
    (z : V) :
    (∑ i, if z ∈ firstNeighbors r i then (if i ∈ flowBall r v then y i else 0) else 0) ≤
    ∑ i, if z ∈ secondNeighbors r i then (if i ∈ flowBall r v then y i else 0) else 0 := by
  classical
  let A := firstNeighbors r v
  let B := secondNeighbors r v
  let K := flowBall r v
  have trunc (p : V → Prop) [DecidablePred p] :
      (∑ i, if p i then (if i ∈ K then y i else 0) else 0) =
      ∑ i ∈ K, if p i then y i else 0 := by
    have hk : Finset.univ.filter (fun i => i ∈ K) = K := by ext i; simp
    calc
      _ = ∑ i, if i ∈ K then (if p i then y i else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i ∈ K <;> simp [h]
      _ = _ := by rw [← Finset.sum_filter, hk]
  rw [trunc (fun i => z ∈ firstNeighbors r i), trunc (fun i => z ∈ secondNeighbors r i)]
  have first (i j : V) : j ∈ firstNeighbors r i ↔ r i j := by simp [firstNeighbors]
  simp only [first]
  by_cases hz : z ∈ K
  · refine (hlocal z hz).trans (Finset.sum_le_sum ?_)
    intro i _
    by_cases h : ballSecond r K i z
    · obtain ⟨hne, hn, j, _, hij, hjz⟩ := h
      have h' := (template_mem_secondNeighbors r i z).2 ⟨hne, hn, j, hij, hjz⟩
      simp [show ballSecond r (flowBall r v) i z from ⟨hne, hn, j, by assumption, hij, hjz⟩, h']
    · simp [K] at h
      simp [h]
  · have incA : A ⊆ K := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl h))
    have incB : B ⊆ K := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr h))
    have nzv : z ≠ v := by
      rintro rfl
      exact hz (Finset.mem_insert_self _ _)
    have nvz : ¬ r v z := fun e => hz (incA ((first v z).2 e))
    have nar {a : V} (ha : a ∈ A) : ¬ r a z := fun e =>
      hz (incB ((template_mem_secondNeighbors r v z).2 ⟨nzv, nvz, a, (first v a).1 ha, e⟩))
    calc
      _ = ∑ b ∈ B, if r b z then y b else 0 := by
        symm
        apply Finset.sum_subset incB
        intro i hi hn
        change i ∈ insert v (A ∪ B) at hi
        rcases Finset.mem_insert.mp hi with e | hi
        · subst i
          simp [nvz]
        · rcases Finset.mem_union.mp hi with ha | hb
          · simp [nar ha]
          · exact (hn hb).elim
      _ ≤ ∑ b ∈ B, ∑ a ∈ A, if r b z then f a b else 0 := by
        apply Finset.sum_le_sum
        intro b hb
        by_cases h : r b z
        · simpa only [if_pos h] using hcol b hb
        · simp [h]
      _ = ∑ a ∈ A, ∑ b ∈ B, if r b z then f a b else 0 := Finset.sum_comm
      _ ≤ ∑ a ∈ A, if z ∈ secondNeighbors r a then y a else 0 := by
        apply Finset.sum_le_sum
        intro a ha
        by_cases h : z ∈ secondNeighbors r a
        · rw [if_pos h]
          refine le_trans (Finset.sum_le_sum ?_) (hrow a ha)
          intro b _
          by_cases e : r b z <;> simp [e]
        · rw [if_neg h]
          apply le_of_eq
          apply Finset.sum_eq_zero
          intro b hb
          by_cases e : r b z
          · rw [if_pos e]
            by_contra hf
            apply h
            apply (template_mem_secondNeighbors r a z).2
            refine ⟨?_, nar ha, b, hsupp a ha b hb hf, e⟩
            rintro rfl
            exact hz (incA ha)
          · simp [e]
      _ ≤ ∑ i ∈ K, if z ∈ secondNeighbors r i then y i else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg incA (by intros; exact Nat.zero_le _)
```
