```lean
open scoped BigOperators

/-- An independent batch outside a maximum independent set admits a large induced
matching into that set, even after reserving blockers. Only the number of
*unreserved* blockers per page enters the multiplicative cost. For a book,
one can reserve all blockers adjacent to its spine. -/
theorem reserved_induced_blocker_matching
    {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I S R : Finset V) (K : ℕ)
    (hI : (I : Set V).Pairwise (fun a b => ¬ G.Adj a b))
    (hmax : ∀ A : Finset V, (A : Set V).Pairwise (fun a b => ¬ G.Adj a b) →
      A.card ≤ I.card)
    (hS : (S : Set V).Pairwise (fun a b => ¬ G.Adj a b))
    (hdis : Disjoint S I)
    (hK : ∀ y ∈ S, ((I \ R).filter (G.Adj y)).card ≤ K) :
    ∃ M : Finset (V × V),
      (∀ e ∈ M, e.1 ∈ S ∧ e.2 ∈ I \ R ∧ G.Adj e.1 e.2) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ G.Adj e.1 f.2) ∧
      S.card ≤ 2 * R.card + 4 * K * M.card := by
  classical
  have hall (A : Finset V) (hA : A ⊆ S) :
      A.card ≤ (I.filter (fun i => ∃ a ∈ A, G.Adj a i)).card := by
    let B := I.filter (fun i => ∃ a ∈ A, G.Adj a i)
    have hBI : B ⊆ I := Finset.filter_subset _ _
    have far {a i : V} (ha : a ∈ A) (hi : i ∈ I \ B) : ¬ G.Adj a i := by
      intro hadj
      exact (Finset.mem_sdiff.mp hi).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, a, ha, hadj⟩)
    have hd : Disjoint A (I \ B) := Finset.disjoint_left.mpr
      fun _ ha hi => Finset.disjoint_left.mp hdis (hA ha) (Finset.mem_sdiff.mp hi).1
    have hu := hmax (A ∪ (I \ B)) (by
      intro a ha b hb hne
      rcases Finset.mem_union.mp ha with ha | ha <;>
        rcases Finset.mem_union.mp hb with hb | hb
      · exact hS (hA ha) (hA hb) hne
      · exact far ha hb
      · exact fun h => far hb ha (G.symm h)
      · exact hI (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 hne)
    rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hBI] at hu
    change A.card ≤ B.card
    have := Finset.card_le_card hBI
    omega
  let Good (A C : Finset V) (M : Finset (V × V)) : Prop :=
    (∀ e ∈ M, e.1 ∈ A ∧ e.2 ∈ I \ C ∧ G.Adj e.1 e.2) ∧
    (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ G.Adj e.1 f.2)
  have go : ∀ n : ℕ, ∀ A C : Finset V, A.card = n → A ⊆ S → R ⊆ C →
      ∃ M, Good A C M ∧ A.card ≤ 2 * C.card + 4 * K * M.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A C hn hAS hRC
      by_cases hsmall : A.card ≤ 2 * C.card
      · exact ⟨∅, by simp [Good], by simpa using hsmall⟩
      let N := I.filter (fun i => ∃ a ∈ A, G.Adj a i)
      let Q := N \ C
      have hN : A.card ≤ N.card := hall A hAS
      have hNQ : N.card ≤ Q.card + C.card := by
        apply le_trans (Finset.card_le_card (show N ⊆ Q ∪ C from ?_))
          (Finset.card_union_le Q C)
        intro i hi
        by_cases hc : i ∈ C
        · exact Finset.mem_union.mpr (Or.inr hc)
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hi, hc⟩))
      have hQI : Q ⊆ I \ R := by
        intro i hi
        have hh := Finset.mem_sdiff.mp hi
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hh.1).1, fun hr => hh.2 (hRC hr)⟩
      have degree (y : V) (hy : y ∈ A) (P : Finset V) (hP : P ⊆ I \ R) :
          (P.filter (G.Adj y)).card ≤ K := by
        apply le_trans (Finset.card_le_card ?_) (hK y (hAS hy))
        intro i hi
        exact Finset.mem_filter.mpr ⟨hP (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
      have hsum : (∑ i ∈ Q, (A.filter (fun y => G.Adj y i)).card) ≤ A.card * K := by
        calc
          _ = ∑ y ∈ A, (Q.filter (G.Adj y)).card := by
            simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
            exact Finset.sum_comm
          _ ≤ ∑ _y ∈ A, K := Finset.sum_le_sum fun y hy => degree y hy Q hQI
          _ = _ := by simp
      have hbig : A.card ≤ 2 * Q.card := by omega
      have hposQ : 0 < Q.card := by omega
      have low : ∃ i ∈ Q, (A.filter (fun y => G.Adj y i)).card ≤ 2 * K := by
        by_contra! hno
        have hbound : Q.card * (2 * K + 1) ≤
            ∑ i ∈ Q, (A.filter (fun y => G.Adj y i)).card := calc
          _ = ∑ _i ∈ Q, (2 * K + 1) := by simp
          _ ≤ _ := Finset.sum_le_sum fun i hi => Nat.succ_le_of_lt (hno i hi)
        have hbad := (hbound.trans hsum).trans (Nat.mul_le_mul_right K hbig)
        nlinarith only [hbad, hposQ]
      obtain ⟨i, hi, hci⟩ := low
      have hiN : i ∈ N := (Finset.mem_sdiff.mp hi).1
      obtain ⟨hiI, y, hy, hyi⟩ := Finset.mem_filter.mp hiN
      let E := A.filter (fun v => G.Adj v i)
      let L := (I \ C).filter (G.Adj y)
      have hEA : E ⊆ A := Finset.filter_subset _ _
      have hyE : y ∈ E := Finset.mem_filter.mpr ⟨hy, hyi⟩
      have hposE : 0 < E.card := Finset.card_pos.mpr ⟨y, hyE⟩
      have heq := Finset.card_sdiff_of_subset hEA
      have hle := Finset.card_le_card hEA
      have hlt : (A \ E).card < n := by omega
      obtain ⟨M, hg, hm⟩ := ih _ hlt (A \ E) (C ∪ L) rfl
        (fun _ h => hAS (Finset.mem_sdiff.mp h).1)
        (fun _ h => Finset.mem_union.mpr (Or.inl (hRC h)))
      have hnot : (y, i) ∉ M := fun h =>
        (Finset.mem_sdiff.mp (hg.1 _ h).1).2 hyE
      refine ⟨insert (y, i) M, ⟨?_, ?_⟩, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact ⟨hy, Finset.mem_sdiff.mpr ⟨hiI, (Finset.mem_sdiff.mp hi).2⟩, hyi⟩
        · obtain ⟨ha, hb, hab⟩ := hg.1 e he
          have hb' := Finset.mem_sdiff.mp hb
          exact ⟨(Finset.mem_sdiff.mp ha).1, Finset.mem_sdiff.mpr
            ⟨hb'.1, fun hc => hb'.2 (Finset.mem_union.mpr (Or.inl hc))⟩, hab⟩
      · intro e he f hf hne
        rcases Finset.mem_insert.mp he with rfl | he <;>
          rcases Finset.mem_insert.mp hf with rfl | hf
        · exact (hne rfl).elim
        · intro hadj
          have hb := Finset.mem_sdiff.mp (hg.1 f hf).2.1
          apply hb.2
          apply Finset.mem_union.mpr
          right
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨hb.1, fun hc => hb.2 (Finset.mem_union.mpr (Or.inl hc))⟩, hadj⟩
        · intro hadj
          have ha := Finset.mem_sdiff.mp (hg.1 e he).1
          exact ha.2 (Finset.mem_filter.mpr ⟨ha.1, hadj⟩)
        · exact hg.2 e he f hf hne
      · have hL : L.card ≤ K := degree y hy (I \ C) (by
          intro j hj
          exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hj).1,
            fun hr => (Finset.mem_sdiff.mp hj).2 (hRC hr)⟩)
        have hu := Finset.card_union_le C L
        have hE : E.card ≤ 2 * K := hci
        have hc : (insert (y, i) M).card = M.card + 1 := by simp [hnot]
        rw [hc, Nat.mul_succ]
        omega
  obtain ⟨M, hg, hc⟩ := go S.card S R rfl (fun _ h => h) (fun _ h => h)
  exact ⟨M, hg.1, hg.2, hc⟩
```
