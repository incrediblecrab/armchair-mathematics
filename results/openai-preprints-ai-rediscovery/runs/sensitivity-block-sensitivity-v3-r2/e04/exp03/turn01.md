```lean
theorem sweep_charge {R I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (dir : R ↪ I) (D : Finset R)
    (hd : ∀ r ∈ D, f (flip x {dir r}) ≠ f x) :
    D.card ≤ sensitivity f := by
  classical
  have hsub : D.map dir ⊆
      Finset.univ.filter (fun i => f (flip x {i}) ≠ f x) := by
    intro i hi
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd r hr⟩
  have hle : D.card ≤ sensitivityAt f x := by
    simpa [sensitivityAt] using Finset.card_le_card hsub
  exact hle.trans (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x))

theorem sweep_reaches_layer {R I : Type} [Fintype R] [Fintype I]
    (f : (I → Bool) → Bool) (pt : Finset R → (I → Bool)) (dir : R ↪ I)
    (step : ∀ S r, r ∉ S → pt (insert r S) = flip (pt S) {dir r})
    {k h : ℕ} (hk : sensitivity f ≤ k) (hh : h + k ≤ Fintype.card R) :
    ∃ S : Finset R, S.card = h ∧ f (pt S) = f (pt ∅) := by
  classical
  induction h with
  | zero => exact ⟨∅, Finset.card_empty, rfl⟩
  | succ h ih =>
    obtain ⟨S, hS, hcolor⟩ := ih (by omega)
    have hnext : ∃ r ∈ Sᶜ, f (pt (insert r S)) = f (pt S) := by
      by_contra! hno
      have hle := sweep_charge f (pt S) dir Sᶜ (by
        intro r hr
        rw [← step S r (Finset.mem_compl.mp hr)]
        exact hno r hr)
      rw [Finset.card_compl, hS] at hle
      omega
    obtain ⟨r, hr, he⟩ := hnext
    exact ⟨insert r S, by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hr), hS],
      he.trans hcolor⟩

theorem sweep_mixed_interval {R I : Type} [Fintype R] [Fintype I]
    (f : (I → Bool) → Bool) (pt : Finset R → (I → Bool)) (dir : R ↪ I)
    (step : ∀ S r, r ∉ S → pt (insert r S) = flip (pt S) {dir r})
    {k h : ℕ} (hk : sensitivity f ≤ k)
    (hlo : k ≤ h) (hhi : h + k ≤ Fintype.card R)
    (hopp : f (pt ∅) ≠ f (pt Finset.univ)) :
    ∃ A B : Finset R, A.card = h ∧ B.card = h ∧ f (pt A) ≠ f (pt B) := by
  classical
  obtain ⟨A, hA, ha⟩ := sweep_reaches_layer f pt dir step hk hhi
  let rev := fun S : Finset R => pt Sᶜ
  have hsrev (S : Finset R) (r : R) (hr : r ∉ S) :
      rev (insert r S) = flip (rev S) {dir r} := by
    have hr' : r ∉ (insert r S)ᶜ := by simp
    have hu : insert r (insert r S)ᶜ = Sᶜ := by
      ext t
      by_cases ht : t = r <;> simp [ht, hr]
    have he := step _ r hr'
    rw [hu] at he
    change pt (insert r S)ᶜ = flip (pt Sᶜ) {dir r}
    rw [he]
    funext i
    by_cases hi : i = dir r <;> simp [flip, hi]
  obtain ⟨T, hT, ht⟩ := sweep_reaches_layer f rev dir hsrev
    (h := Fintype.card R - h) hk (by omega)
  refine ⟨A, Tᶜ, hA, ?_, ?_⟩
  · rw [Finset.card_compl, hT]
    omega
  · change f (pt Tᶜ) = f (pt (∅ : Finset R)ᶜ) at ht
    simpa [ha, ht] using hopp
```
