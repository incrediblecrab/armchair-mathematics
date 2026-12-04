```lean
namespace IncScreen

private theorem pair_count {ι V : Type} (A : Finset ι) (B : Finset V)
    (N : ι → Finset V) (hsub : ∀ i ∈ A, N i ⊆ B)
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
    exact Finset.mem_powersetCard.mpr ⟨fun x hx => hsub i hi (hs hx),hc⟩
  have h := Finset.card_le_card hu
  rw [Finset.card_biUnion hd, Finset.card_powersetCard] at h
  simpa only [F, Finset.card_powersetCard] using h

private theorem sq_pair (n : ℕ) : n^2 = 2 * n.choose 2 + n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show (n+1).choose 2 = n.choose 1 + n.choose 2 from Nat.choose_succ_succ n 1,
      Nat.choose_one_right]
    nlinarith

private theorem two_part_bound {ι V : Type} (A : Finset ι) (B : Finset V)
    (N : ι → Finset V) {b t : ℕ} (hA : A.card ≤ b) (hB : B.card ≤ b)
    (ht : b ≤ t^2) (hs : ∀ i ∈ A, N i ⊆ B)
    (hr : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      ∀ x ∈ N i, ∀ y ∈ N i, x ≠ y → x ∈ N j → y ∉ N j) :
    ∑ i ∈ A, (N i).card ≤ b*(t+1) := by
  have hp := pair_count A B N hs hr
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℕ)) (fun i => (N i).card)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  let e := ∑ i ∈ A, (N i).card
  have hsq : e^2 ≤ A.card * (e + 2 * B.card.choose 2) := by
    apply hcs.trans
    apply Nat.mul_le_mul_left
    simp only [e, sq_pair, Finset.sum_add_distrib, ← Finset.mul_sum]
    omega
  have hb : 2 * B.card.choose 2 ≤ b^2 := by
    have := Nat.pow_le_pow_left hB 2
    have := sq_pair B.card
    omega
  have hu : e^2 ≤ b * (e + b^2) :=
    hsq.trans (Nat.mul_le_mul hA (Nat.add_le_add_left hb e))
  by_contra! h
  change b*(t+1) < e at h
  have h₁ := Nat.mul_lt_mul_of_pos_right h (by omega : 0 < e)
  have h₂ := Nat.mul_le_mul_left (b*t) (by nlinarith only [h] : b*t ≤ e)
  have h₃ := Nat.mul_le_mul_left (b^2) ht
  nlinarith only [hu,h₁,h₂,h₃]

open scoped Classical in
theorem link_arc_bound {I V : Type} (G : SimpleGraph V)
    (J : Finset I) (S : I → Finset V) (U : Finset V)
    (hU : U = J.biUnion S) (hdis : (J : Set I).PairwiseDisjoint S)
    {b t : ℕ} (hsize : ∀ i ∈ J, (S i).card ≤ b) (ht : b ≤ t^2)
    (hind : ∀ i ∈ J, G.IsIndepSet (S i : Set V))
    (hrect : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y →
      ∀ z ∈ S j, ∀ w ∈ S j, z ≠ w →
      G.Adj x z → G.Adj x w → G.Adj y z → ¬ G.Adj y w) :
    ∑ x ∈ U, (U.filter (G.Adj x)).card ≤ J.card^2 * (b*(t+1)) := by
  classical
  let N (j : I) (x : V) := (S j).filter (G.Adj x)
  have cover (x : V) : (U.filter (G.Adj x)).card ≤ ∑ j ∈ J, (N j x).card := by
    apply le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro z hz
    obtain ⟨hzU,hxz⟩ := Finset.mem_filter.mp hz
    rw [hU] at hzU
    obtain ⟨j,hj,hzj⟩ := Finset.mem_biUnion.mp hzU
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨hzj,hxz⟩⟩
  have bound (i : I) (hi : i ∈ J) (j : I) (hj : j ∈ J) :
      ∑ x ∈ S i, (N j x).card ≤ b*(t+1) := by
    apply two_part_bound (S i) (S j) _ (hsize i hi) (hsize j hj) ht
      (fun x _ => Finset.filter_subset _ _)
    intro x hx y hy hxy z hz w hw hzw hz' hw'
    obtain ⟨hzj,hxz⟩ := Finset.mem_filter.mp hz
    obtain ⟨hwj,hxw⟩ := Finset.mem_filter.mp hw
    by_cases hij : i = j
    · subst j
      exact hind i hi hx hzj hxz.ne hxz
    · exact hrect i hi j hj hij x hx y hy hxy z hzj w hwj hzw
        hxz hxw (Finset.mem_filter.mp hz').2 (Finset.mem_filter.mp hw').2
  calc
    _ ≤ ∑ x ∈ U, ∑ j ∈ J, (N j x).card := Finset.sum_le_sum (fun x _ => cover x)
    _ = ∑ i ∈ J, ∑ j ∈ J, ∑ x ∈ S i, (N j x).card := by
      rw [hU, Finset.sum_biUnion hdis]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ ≤ ∑ _i ∈ J, ∑ _j ∈ J, b*(t+1) :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => bound i hi j hj))
    _ = _ := by simp [sq, Nat.mul_assoc]

end IncScreen
```
