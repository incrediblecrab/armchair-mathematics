import Mathlib

namespace Problem

structure IsOriented {V : Type} (r : V → V → Prop) : Prop where
  loopless : ∀ v, ¬ r v v
  asymmetric : ∀ {u v}, r u v → ¬ r v u

noncomputable def firstNeighbors {V : Type} [Fintype V] (r : V → V → Prop) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (r v)

noncomputable def secondNeighbors {V : Type} [Fintype V] (r : V → V → Prop) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun w =>
    w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w)

def P : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop), IsOriented r →
    ∃ v, (firstNeighbors r v).card ≤ (secondNeighbors r v).card


theorem necessary_closed_bad_kernel {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r) (v : V)
    (hmin : ∀ x, (firstNeighbors r v).card ≤ (firstNeighbors r x).card)
    (hbad : ∀ x, x = v ∨ r v x →
      (secondNeighbors r x).card < (firstNeighbors r x).card) :
    let A := firstNeighbors r v
    let B := secondNeighbors r v
    let K := A ∪ B
    B.card < A.card ∧
      (∀ a ∈ A, firstNeighbors r a ⊆ K) ∧
      ∀ a ∈ A, ∀ b ∈ firstNeighbors r a,
        (secondNeighbors r a ∩ K).card + (A.card - (firstNeighbors r b ∩ K).card) <
          (firstNeighbors r a).card := by
  classical
  let N := firstNeighbors r
  let S := secondNeighbors r
  let K := N v ∪ S v
  change (S v).card < (N v).card ∧ (∀ a ∈ N v, N a ⊆ K) ∧
    ∀ a ∈ N v, ∀ b ∈ N a,
      (S a ∩ K).card + ((N v).card - (N b ∩ K).card) < (N a).card
  have nm (x y : V) : y ∈ N x ↔ r x y := by simp [N, firstNeighbors]
  have outside {x y z : V} (hxy : y ∈ N x) (hyz : z ∈ N y) (hz : z ∉ N x) :
      z ∈ S x := by
    have hne : z ≠ x := by
      rintro rfl
      exact hr.asymmetric ((nm x y).1 hxy) ((nm y x).1 hyz)
    have hnr : ¬ r x z := fun e => hz ((nm x z).2 e)
    simpa only [S, secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      using (show z ≠ x ∧ ¬ r x z ∧ ∃ t, r x t ∧ r t z from
        ⟨hne, hnr, y, (nm x y).1 hxy, (nm y z).1 hyz⟩)
  have closed (a : V) (ha : a ∈ N v) : N a ⊆ K := by
    intro b hb
    by_cases h : b ∈ N v
    · exact Finset.mem_union.mpr (Or.inl h)
    · exact Finset.mem_union.mpr (Or.inr (outside ha hb h))
  refine ⟨hbad v (Or.inl rfl), closed, ?_⟩
  intro a ha b hb
  have sub : N b \ K ⊆ S a \ K := by
    intro z hz
    obtain ⟨hbz, hout⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨outside hb hbz (fun e => hout (closed a ha e)), hout⟩
  have split (T : Finset V) : (T ∩ K).card + (T \ K).card = T.card := by
    have hd : Disjoint (T ∩ K) (T \ K) :=
      Finset.disjoint_left.mpr (fun _ hi he =>
        (Finset.mem_sdiff.mp he).2 (Finset.mem_inter.mp hi).2)
    have he : T ∩ K ∪ (T \ K) = T := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [← Finset.card_union_of_disjoint hd, he]
  have h₁ := split (N b)
  have h₂ := split (S a)
  have h₃ := Finset.card_le_card sub
  have h₄ : (N v).card ≤ (N b).card := hmin b
  have h₅ : (S a).card < (N a).card := hbad a (Or.inr ((nm v a).1 ha))
  omega

private def localSixEdge (x y : Fin 16) : Bool :=
  let i := x.val
  let j := y.val
  let step := (j + 5 - i) % 5
  decide (
    (i = 0 ∧ 1 ≤ j ∧ j ≤ 6) ∨
    (1 ≤ i ∧ i ≤ 5 ∧ 1 ≤ j ∧ j ≤ 5 ∧ (step = 1 ∨ step = 2)) ∨
    (i = 6 ∧ 1 ≤ j ∧ j ≤ 5) ∨
    (1 ≤ i ∧ i ≤ 6 ∧ 7 ≤ j ∧ j ≤ 11) ∨
    (7 ≤ i ∧ i ≤ 11 ∧ 7 ≤ j ∧ j ≤ 11 ∧ (step = 1 ∨ step = 2)) ∨
    (7 ≤ i ∧ i ≤ 11 ∧ 12 ≤ j) ∨
    (12 ≤ i ∧ 1 ≤ j ∧ j ≤ 6))

private def localSixN (x : Fin 16) : Finset (Fin 16) :=
  Finset.univ.filter (fun y => localSixEdge x y = true)

private def localSixS (x : Fin 16) : Finset (Fin 16) :=
  Finset.univ.filter (fun y => y ≠ x ∧ ¬ localSixEdge x y = true ∧
    ∃ z, localSixEdge x z = true ∧ localSixEdge z y = true)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem degree_six_closed_neighborhood_obstruction :
    ∃ (r : Fin 16 → Fin 16 → Prop) (v : Fin 16), IsOriented r ∧
      (firstNeighbors r v).card = 6 ∧
      (∀ x, 6 ≤ (firstNeighbors r x).card) ∧
      ∀ x, x = v ∨ r v x → (secondNeighbors r x).card < (firstNeighbors r x).card := by
  have hc : (∀ i, ¬ localSixEdge i i = true) ∧
      (∀ i j, localSixEdge i j = true → ¬ localSixEdge j i = true) ∧
      (localSixN 0).card = 6 ∧ (∀ i, 6 ≤ (localSixN i).card) ∧
      ∀ i, i = 0 ∨ localSixEdge 0 i = true → (localSixS i).card < (localSixN i).card := by
    decide
  obtain ⟨hl, has, h0, hm, hb⟩ := hc
  classical
  let r := fun i j => localSixEdge i j = true
  have hn (i) : firstNeighbors r i = localSixN i := by
    ext j
    simp [r, firstNeighbors, localSixN]
  have hs (i) : secondNeighbors r i = localSixS i := by
    ext j
    simp [r, secondNeighbors, localSixS]
  refine ⟨r, 0, ⟨hl, fun {i j} => has i j⟩, ?_, ?_, ?_⟩
  · simpa only [hn] using h0
  · simpa only [hn] using hm
  · simpa only [hn, hs] using hb

theorem min_degree_local_half_bound {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r) (v : V)
    (hpos : 0 < (firstNeighbors r v).card)
    (hmin : ∀ a ∈ firstNeighbors r v, (firstNeighbors r v).card ≤ (firstNeighbors r a).card) :
    (firstNeighbors r v).card + 1 ≤ 2 * (secondNeighbors r v).card := by
  classical
  let A := firstNeighbors r v
  let S := secondNeighbors r v
  let O (a : V) := A.filter (r a)
  let I (a : V) := A.filter (fun b => r b a)
  change A.card + 1 ≤ 2 * S.card
  have bal : (∑ a ∈ A, (O a).card) = ∑ b ∈ A, (I b).card := by
    calc
      (∑ a ∈ A, (O a).card) = ∑ a ∈ A, ∑ b ∈ A, (if r a b then 1 else 0 : ℕ) := by
        first
        | simpa [O]
        | simp only [O, Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ b ∈ A, ∑ a ∈ A, (if r a b then 1 else 0 : ℕ) := by rw [Finset.sum_comm]
      _ = ∑ b ∈ A, (I b).card := by
        first
        | simpa [I]
        | simp only [I, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hex : ∃ a ∈ A, (O a).card ≤ (I a).card := by
    by_contra! h
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (show 0 < A.card from hpos)
    have hlt : (∑ a ∈ A, (I a).card) < ∑ a ∈ A, (O a).card :=
      Finset.sum_lt_sum (fun a ha => (h a ha).le) ⟨t, ht, h t ht⟩
    exact (ne_of_lt hlt) bal.symm
  obtain ⟨a, ha, hai⟩ := hex
  have disj : Disjoint (O a) (I a) := by
    apply Finset.disjoint_left.mpr
    intro b ho hi
    exact hr.asymmetric (Finset.mem_filter.mp ho).2 (Finset.mem_filter.mp hi).2
  have hnot : a ∉ O a ∪ I a := by
    intro h
    rcases Finset.mem_union.mp h with ho | hi
    · exact hr.loopless a (Finset.mem_filter.mp ho).2
    · exact hr.loopless a (Finset.mem_filter.mp hi).2
  have sub : insert a (O a ∪ I a) ⊆ A := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ha
    · rcases Finset.mem_union.mp hb with ho | hi
      · exact (Finset.mem_filter.mp ho).1
      · exact (Finset.mem_filter.mp hi).1
  have cap : (O a).card + (I a).card + 1 ≤ A.card := by
    simpa [hnot, Finset.card_union_of_disjoint disj] using Finset.card_le_card sub
  have hva : r v a := by simpa [A, firstNeighbors] using ha
  have cover : firstNeighbors r a ⊆ O a ∪ S := by
    intro z hz
    have haz : r a z := by simpa [firstNeighbors] using hz
    by_cases hin : z ∈ A
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hin, haz⟩))
    · have hne : z ≠ v := by
        rintro rfl
        exact hr.asymmetric hva haz
      have hvz : ¬ r v z := by simpa [A, firstNeighbors] using hin
      apply Finset.mem_union.mpr
      right
      simpa only [S, secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
        using (show z ≠ v ∧ ¬ r v z ∧ ∃ u, r v u ∧ r u z from ⟨hne, hvz, a, hva, haz⟩)
  have count : (firstNeighbors r a).card ≤ (O a).card + S.card :=
    (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have lower : A.card ≤ (firstNeighbors r a).card := hmin a ha
  omega



end Problem
