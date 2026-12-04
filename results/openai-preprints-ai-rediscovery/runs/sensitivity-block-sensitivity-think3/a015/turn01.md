```lean
namespace QuietTriangle

noncomputable def exterior {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (B : Finset I) : Finset I := by
  classical
  exact Finset.univ.filter fun i =>
    i ∉ B ∧ f (flip (flip x B) {i}) ≠ f (flip x B)

noncomputable def contact {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (B C : Finset I) : ℕ := by
  classical
  exact ((exterior f x B) ∩ C).card + ((exterior f x C) ∩ B).card

private theorem density {K : Type} (w : K → K → ℕ)
    (symm : ∀ i j, w i j = w j i) (diag : ∀ i, w i i = 0)
    (S : Finset K)
    (tri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      2 ≤ w a b + w a c + w b c) :
    S.card ^ 2 ≤ (∑ a ∈ S, ∑ b ∈ S, w a b) + 2 * S.card := by
  classical
  revert tri
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro tri
    by_cases hz : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ w a b = 0
    · obtain ⟨a, ha, b, hb, hab, wab⟩ := hz
      let T := (S.erase a).erase b
      have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      have ltS : T ⊂ S :=
        lt_trans (Finset.erase_ssubset hb') (Finset.erase_ssubset ha)
      have sub : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have na : a ∉ T := fun h =>
        Finset.notMem_erase a S ((Finset.erase_subset _ _) h)
      have nb : b ∉ T := Finset.notMem_erase _ _
      have na' : a ∉ insert b T := by simp [hab, na]
      have ins : insert a (insert b T) = S := by
        rw [show insert b T = S.erase a from Finset.insert_erase hb', Finset.insert_erase ha]
      have cardS : S.card = T.card + 2 := by
        rw [← ins, Finset.card_insert_of_notMem na', Finset.card_insert_of_notMem nb] <;> omega
      have ind := ih T ltS (fun i hi j hj k hk =>
        tri i (sub hi) j (sub hj) k (sub hk))
      have hc : (∑ _c ∈ T, (2 : ℕ)) ≤ ∑ c ∈ T, (w a c + w b c) := by
        apply Finset.sum_le_sum
        intro c h
        have hac : a ≠ c := fun e => na (e.symm ▸ h)
        have hbc : b ≠ c := fun e => nb (e.symm ▸ h)
        simpa only [wab, zero_add] using tri a ha b hb c (sub h) hab hac hbc
      have cross : 2 * T.card ≤ (∑ c ∈ T, w a c) + ∑ c ∈ T, w b c := by
        simpa [Finset.sum_add_distrib, Nat.mul_comm] using hc
      have col (i : K) : (∑ j ∈ T, w j i) = ∑ j ∈ T, w i j :=
        Finset.sum_congr rfl fun j _ => symm j i
      have expand : (∑ i ∈ S, ∑ j ∈ S, w i j) =
          (∑ i ∈ T, ∑ j ∈ T, w i j) +
            2 * ((∑ j ∈ T, w a j) + ∑ j ∈ T, w b j) := by
        rw [← ins]
        simp only [Finset.sum_insert na', Finset.sum_insert nb, diag, wab,
          show w b a = 0 from (symm b a).trans wab, zero_add, add_zero,
          Finset.sum_add_distrib]
        rw [col a, col b] <;> omega
      rw [cardS, expand]
      nlinarith only [ind, cross]
    · have row (a : K) (ha : a ∈ S) : S.card ≤ (∑ b ∈ S, w a b) + 1 := by
        have pos : (∑ _b ∈ S.erase a, (1 : ℕ)) ≤ ∑ b ∈ S.erase a, w a b := by
          apply Finset.sum_le_sum
          intro b hb
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hb
          have h : w a b ≠ 0 := fun e => hz ⟨a, ha, b, hmem, hne.symm, e⟩
          omega
        have p : (S.erase a).card ≤ ∑ b ∈ S.erase a, w a b := by simpa using pos
        have q : (∑ b ∈ S.erase a, w a b) ≤ ∑ b ∈ S, w a b :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
        have e := Finset.card_erase_add_one ha
        omega
      have total : S.card ^ 2 ≤ (∑ a ∈ S, ∑ b ∈ S, w a b) + S.card := by
        simpa [Finset.sum_add_distrib, pow_two] using
          (Finset.sum_le_sum (s := S) fun a ha => row a ha)
      omega

/-- A necessary local pattern for the proposed 13-block seed: three rows have at
most one endpoint crossing into one another, counting both directions. More
generally the stated budget suffices, without any symmetry of the truth table.
For `m > 2*v` minimal sensitive rows at endpoints of sensitivity at most `v`,
each row has an internal crossing, so its exterior contributes at most `v-1`. -/
theorem quiet_three {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (W : K → Finset I)
    (disj : Pairwise fun i j => Disjoint (W i) (W j))
    (budget : 2 * (∑ i, (exterior f x (W i)).card) + 2 * Fintype.card K <
      (Fintype.card K) ^ 2) :
    ∃ i j k : K, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      contact f x (W i) (W j) + contact f x (W i) (W k) +
        contact f x (W j) (W k) ≤ 1 := by
  classical
  let a (i j : K) := ((exterior f x (W i)) ∩ W j).card
  let w (i j : K) := a i j + a j i
  have diag (i : K) : a i i = 0 := by
    change ((exterior f x (W i)) ∩ W i).card = 0
    apply Finset.card_eq_zero.mpr
    ext z
    simp [exterior] <;> tauto
  have per (i : K) : (∑ j, a i j) ≤ (exterior f x (W i)).card := by
    let R (j : K) := (exterior f x (W i)) ∩ W j
    have hcard : (Finset.univ.biUnion R).card = ∑ j, (R j).card := by
      apply Finset.card_biUnion
      intro j _ k _ hjk
      apply (disj hjk).mono <;> intro z hz <;> exact (Finset.mem_inter.mp hz).2
    change (∑ j, (R j).card) ≤ _
    rw [← hcard]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_inter.mp hj).1
  have total : (∑ i, ∑ j, a i j) ≤ ∑ i, (exterior f x (W i)).card :=
    Finset.sum_le_sum fun i _ => per i
  have weight : (∑ i, ∑ j, w i j) = 2 * (∑ i, ∑ j, a i j) := by
    simp only [w, Finset.sum_add_distrib]
    rw [show (∑ i, ∑ j, a j i) = ∑ i, ∑ j, a i j from Finset.sum_comm] <;> omega
  by_contra hn
  have tri : ∀ i ∈ (Finset.univ : Finset K), ∀ j ∈ Finset.univ, ∀ k ∈ Finset.univ,
      i ≠ j → i ≠ k → j ≠ k → 2 ≤ w i j + w i k + w j k := by
    intro i _ j _ k _ hij hik hjk
    have h : ¬ (w i j + w i k + w j k ≤ 1) :=
      fun small => hn ⟨i, j, k, hij, hik, hjk, small⟩
    omega
  have bound := density w (fun i j => Nat.add_comm _ _)
    (fun i => by simp [w, diag]) Finset.univ tri
  rw [Finset.card_univ, weight] at bound
  omega

end QuietTriangle
```
