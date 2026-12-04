```lean
theorem syn_teach {A Z : Type} (F : A → Z → Bool) (r : ℕ)
    (T : Finset A) (ht : T.Nonempty) (hn : T.card ≤ 2 ^ r) :
    ∃ t ∈ T, ∃ Q : Finset Z, Q.card ≤ r ∧
      ∀ u ∈ T, (∀ z ∈ Q, F t z = F u z) → F t = F u := by
  classical
  induction r generalizing T with
  | zero =>
    obtain ⟨a, ha⟩ := ht
    refine ⟨a, ha, ∅, by simp, ?_⟩
    intro u hu _
    have h1 : T.card ≤ 1 := by simpa using hn
    rw [Finset.card_le_one.mp h1 ha hu]
  | succ r ih =>
    obtain ⟨a, ha⟩ := ht
    by_cases same : ∀ u ∈ T, F a = F u
    · exact ⟨a, ha, ∅, by simp, fun u hu _ => same u hu⟩
    push_neg at same
    obtain ⟨v, hv, hav⟩ := same
    obtain ⟨z, hz⟩ : ∃ z, F a z ≠ F v z := by
      by_contra! h
      exact hav (funext h)
    let U := T.filter fun t => F t z = F a z
    let V := T.filter fun t => F t z ≠ F a z
    have hd : Disjoint U V := Finset.disjoint_left.mpr fun _ h h' =>
      (Finset.mem_filter.mp h').2 (Finset.mem_filter.mp h).2
    have huv : U ∪ V = T := by
      ext t
      by_cases h : F t z = F a z <;> simp [U, V, h]
    have hs := Finset.card_union_of_disjoint hd
    rw [huv] at hs
    rw [pow_succ] at hn
    obtain ⟨W, hw, hwcard, hwsub, hwtest⟩ :
        ∃ W : Finset A, W.Nonempty ∧ W.card ≤ 2 ^ r ∧ W ⊆ T ∧
          ∀ t ∈ W, ∀ u ∈ T, F t z = F u z → u ∈ W := by
      by_cases he : U.card ≤ V.card
      · refine ⟨U, ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩, by omega,
          Finset.filter_subset _ _, ?_⟩
        intro t ht u hu h
        exact Finset.mem_filter.mpr ⟨hu, h ▸ (Finset.mem_filter.mp ht).2⟩
      · refine ⟨V, ⟨v, Finset.mem_filter.mpr ⟨hv, Ne.symm hz⟩⟩, by omega,
          Finset.filter_subset _ _, ?_⟩
        intro t ht u hu h
        exact Finset.mem_filter.mpr ⟨hu, h ▸ (Finset.mem_filter.mp ht).2⟩
    obtain ⟨t, htw, Q, hq, htest⟩ := ih W hw hwcard
    refine ⟨t, hwsub htw, insert z Q, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hq)
    · intro u hu huq
      apply htest u (hwtest t htw u hu (huq z (Finset.mem_insert_self _ _)))
      exact fun q h => huq q (Finset.mem_insert_of_mem h)

theorem syn_rank_budget {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
    (g : G → Bool) (H : I → G) (r k : ℕ) (hr : Fintype.card G ≤ 2 ^ r)
    (relevant : ∀ i, ∃ z, g (z + H i) ≠ g z)
    (cap : ∀ z, (Finset.univ.filter fun i => g (z + H i) ≠ g z).card ≤ k) :
    Fintype.card I ≤ r * k := by
  classical
  obtain ⟨t, _, Q, hQ, htest⟩ := syn_teach (fun t z : G => g (z + t)) r
    Finset.univ Finset.univ_nonempty (by simpa using hr)
  let S (q : G) := Finset.univ.filter fun i => g (q + t + H i) ≠ g (q + t)
  have hc : (Finset.univ : Finset I) ⊆ Q.biUnion S := by
    intro i _
    apply Finset.mem_biUnion.mpr
    by_contra! h
    obtain ⟨z, hz⟩ := relevant i
    have he := htest (t + H i) (Finset.mem_univ _) (by
      intro q hq
      have hh := h q hq
      simpa [S, add_assoc, eq_comm] using hh)
    have hh := congrFun he (z - t)
    exact hz (by simpa only [← add_assoc, sub_add_cancel] using hh.symm)
  calc
    Fintype.card I = (Finset.univ : Finset I).card := rfl
    _ ≤ (Q.biUnion S).card := Finset.card_le_card hc
    _ ≤ ∑ q ∈ Q, (S q).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, k := Finset.sum_le_sum fun q _ => cap (q + t)
    _ = Q.card * k := by simp
    _ ≤ r * k := Nat.mul_le_mul_right k hQ
```
