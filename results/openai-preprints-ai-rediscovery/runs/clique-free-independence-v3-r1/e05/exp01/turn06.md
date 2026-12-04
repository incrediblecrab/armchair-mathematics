```lean
namespace IncScreen

theorem pair_budget {ι β : Type*} [DecidableEq β]
    (A : Finset ι) (B : Finset β) (N : ι → Finset β)
    (hsub : ∀ i ∈ A, N i ⊆ B)
    (hrect : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      ∀ x ∈ N i, ∀ y ∈ N i, x ≠ y → x ∈ N j → y ∉ N j) :
    ∑ i ∈ A, (N i).card.choose 2 ≤ B.card.choose 2 := by
  classical
  let F := fun i => (N i).powersetCard 2
  have hd : (A : Set ι).PairwiseDisjoint F := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro S hSi hSj
    obtain ⟨hSi', hc⟩ := Finset.mem_powersetCard.mp hSi
    obtain ⟨hSj', _⟩ := Finset.mem_powersetCard.mp hSj
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    exact hrect i hi j hj hij x (hSi' hx) y (hSi' hy) hxy (hSj' hx) (hSj' hy)
  have hu : A.biUnion F ⊆ B.powersetCard 2 := by
    intro S hS
    obtain ⟨i,hi,hSi⟩ := Finset.mem_biUnion.mp hS
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hSi
    exact Finset.mem_powersetCard.mpr ⟨fun x hx => hsub i hi (hs hx), hc⟩
  have h := Finset.card_le_card hu
  rw [Finset.card_biUnion hd, Finset.card_powersetCard] at h
  simpa only [F, Finset.card_powersetCard] using h

theorem square_choose (n : ℕ) : n ^ 2 = 2 * n.choose 2 + n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show (n+1).choose 2 = n.choose 1 + n.choose 2 from Nat.choose_succ_succ n 1,
      Nat.choose_one_right]
    nlinarith

theorem cross_second_moment {ι β : Type*}
    (A : Finset ι) (B : Finset β) (N : ι → Finset β)
    (hpair : ∑ i ∈ A, (N i).card.choose 2 ≤ B.card.choose 2) :
    (∑ i ∈ A, (N i).card)^2 ≤
      A.card * ((∑ i ∈ A, (N i).card) + 2 * B.card.choose 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℕ))
    (fun i => (N i).card)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  apply hcs.trans
  apply Nat.mul_le_mul_left
  simp only [square_choose, Finset.sum_add_distrib, ← Finset.mul_sum]
  omega

theorem cross_bound {ι β : Type*}
    (A : Finset ι) (B : Finset β) (N : ι → Finset β) {b t : ℕ}
    (hpair : ∑ i ∈ A, (N i).card.choose 2 ≤ B.card.choose 2)
    (ha : A.card ≤ b) (hb : B.card ≤ b) (ht : b ≤ t^2) :
    ∑ i ∈ A, (N i).card ≤ b * (t + 1) := by
  let e := ∑ i ∈ A, (N i).card
  have hs : e^2 ≤ A.card * (e + 2 * B.card.choose 2) :=
    cross_second_moment A B N hpair
  have hB : 2 * B.card.choose 2 ≤ b^2 := by
    have h := Nat.pow_le_pow_left hb 2
    have h' := square_choose B.card
    omega
  have hu : e^2 ≤ b * (e + b^2) :=
    hs.trans (Nat.mul_le_mul ha (Nat.add_le_add_left hB e))
  by_contra! h
  change b * (t+1) < e at h
  have hpos : 0 < e := by omega
  have h₁ := Nat.mul_lt_mul_of_pos_right h hpos
  have h₂ : b * t * (b * t) ≤ b * t * e :=
    Nat.mul_le_mul_left _ (by nlinarith only [h] : b*t ≤ e)
  have h₃ := Nat.mul_le_mul_left (b^2) ht
  nlinarith only [hu, h₁, h₂, h₃]

end IncScreen
```
