```lean
theorem quint12_profile_arithmetic (a b c : ℤ)
    (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h3 : 0 ≤ 10 + 56*a - 21*b + 6*c)
    (h4 : 0 ≤ 75 + 189*a - 64*b + 14*c)
    (hL : 18 ≤ 15 - 12*a + 4*b - c) :
    (a = 0 ∧ b = 3 ∧ c = 9) ∨ (a = 0 ∧ b = 4 ∧ c = 13) := by
  have lo : 8 + 16*a ≤ 3*b := by linarith
  have hi : 8*b ≤ 33 + 21*a := by linarith
  have hzero : a = 0 := by omega
  subst a
  have hb : b = 3 ∨ b = 4 := by omega
  rcases hb with rfl | rfl
  · exact Or.inl ⟨rfl, rfl, by omega⟩
  · exact Or.inr ⟨rfl, rfl, by omega⟩

private abbrev quint12Pairs := (Finset.univ : Finset (Fin 12)).powersetCard 2

private theorem quint12_pair_sum (s : Finset (Fin 12)) (v : ℕ) :
    (∑ e ∈ quint12Pairs, if e ∈ s.powersetCard 2 then v else 0) =
      s.card.choose 2 * v := by
  classical
  have hs : s.powersetCard 2 ⊆ quint12Pairs := by
    intro e he
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp he).2⟩
  have hf : quint12Pairs.filter (fun e => e ∈ s.powersetCard 2) =
      s.powersetCard 2 := by
    ext e
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨hs h, h⟩⟩
  rw [← Finset.sum_filter, hf]
  simp [Finset.card_powersetCard]

private def quint12Load (ts qs : Finset (Finset (Fin 12))) (e : Finset (Fin 12)) : ℕ :=
  (∑ q ∈ qs, if e ∈ q.powersetCard 2 then 1 else 0) +
  (∑ t ∈ ts, if e ∈ (tᶜ).powersetCard 2 then 1 else 0)

private theorem quint12_obstruction (ts qs : Finset (Finset (Fin 12)))
    (ht : ∀ t ∈ ts, t.card = 3) (hq : ∀ q ∈ qs, q.card = 4)
    (hn : ts.Nonempty) (hm : ∀ e ∈ quint12Pairs, 5 ∣ quint12Load ts qs e) :
    180 ≤ qs.card * 6 + ts.card * 36 := by
  classical
  obtain ⟨t, htm⟩ := hn
  have hc (a : Finset (Fin 12)) (ha : a ∈ ts) : (aᶜ).card = 9 := by
    simp [Finset.card_compl, ht a ha]
  have lower (e : Finset (Fin 12)) (he : e ∈ quint12Pairs) :
      (if e ∈ (tᶜ).powersetCard 2 then 5 else 0) ≤ quint12Load ts qs e := by
    split_ifs with h
    · have hp := Finset.single_le_sum
          (f := fun a : Finset (Fin 12) => if e ∈ (aᶜ).powersetCard 2 then 1 else (0 : ℕ))
          (fun a _ => Nat.zero_le _) htm
      simp only [if_pos h] at hp
      have hd := hm e he
      unfold quint12Load at hd ⊢
      omega
    · exact Nat.zero_le _
  have count (A : Finset (Finset (Fin 12))) (g : Finset (Fin 12) → Finset (Fin 12))
      (k : ℕ) (hk : ∀ a ∈ A, (g a).card = k) :
      (∑ e ∈ quint12Pairs, ∑ a ∈ A, if e ∈ (g a).powersetCard 2 then 1 else (0 : ℕ)) =
        A.card * k.choose 2 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _a ∈ A, k.choose 2 := Finset.sum_congr rfl
        (fun a ha => by rw [quint12_pair_sum, hk a ha, Nat.mul_one])
      _ = _ := by simp
  have hl := Finset.sum_le_sum lower
  rw [quint12_pair_sum, hc t htm] at hl
  unfold quint12Load at hl
  rw [Finset.sum_add_distrib, count qs id 4 hq, count ts (fun a => aᶜ) 9 hc] at hl
  exact hl
```
