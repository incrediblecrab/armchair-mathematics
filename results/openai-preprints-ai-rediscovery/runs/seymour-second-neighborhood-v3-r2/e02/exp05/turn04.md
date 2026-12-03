```lean
theorem internal_arc_capacity {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r) (S : Finset V) :
    2 * (∑ x ∈ S, (firstNeighbors r x ∩ S).card) + S.card ≤ S.card * S.card := by
  classical
  let R := fun x y => r y x
  have count (f : V → V → Prop) (x : V) :
      (firstNeighbors f x ∩ S).card = ∑ y ∈ S, if f x y then (1 : ℕ) else 0 := by
    have e : firstNeighbors f x ∩ S = S.filter (f x) := by
      ext z
      simp [firstNeighbors, and_comm]
    rw [e, ← Finset.sum_filter]
    simp
  have flip : (∑ x ∈ S, (firstNeighbors r x ∩ S).card) =
      ∑ y ∈ S, (firstNeighbors R y ∩ S).card := by
    calc
      _ = ∑ x ∈ S, ∑ y ∈ S, if r x y then (1 : ℕ) else 0 :=
        Finset.sum_congr rfl fun x _ => count r x
      _ = ∑ y ∈ S, ∑ x ∈ S, if r x y then (1 : ℕ) else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun y _ => (count R y).symm
  have row (x : V) (hx : x ∈ S) :
      (firstNeighbors r x ∩ S).card + (firstNeighbors R x ∩ S).card + 1 ≤ S.card := by
    let O := firstNeighbors r x ∩ S
    let I := firstNeighbors R x ∩ S
    have dis : Disjoint O I := by
      apply Finset.disjoint_left.mpr
      intro z ho hi
      have h₁ : r x z := by simpa [firstNeighbors] using (Finset.mem_inter.mp ho).1
      have h₂ : r z x := by simpa [firstNeighbors, R] using (Finset.mem_inter.mp hi).1
      exact hr.asymmetric h₁ h₂
    have hn : x ∉ O ∪ I := by simp [O, I, firstNeighbors, R, hr.loopless x]
    have sub : insert x (O ∪ I) ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · rcases Finset.mem_union.mp hz with h | h <;> exact (Finset.mem_inter.mp h).2
    simpa [hn, Finset.card_union_of_disjoint dis] using Finset.card_le_card sub
  calc
    _ = ∑ x ∈ S, ((firstNeighbors r x ∩ S).card +
        (firstNeighbors R x ∩ S).card + 1) := by
      simp [Finset.sum_add_distrib, ← flip, two_mul]
    _ ≤ ∑ _x ∈ S, S.card := Finset.sum_le_sum row
    _ = _ := by simp [nsmul_eq_mul]

theorem six_root_good_child_of_second_le_four {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r) (v : V)
    (hdeg : (firstNeighbors r v).card = 6)
    (hmin : ∀ x, 6 ≤ (firstNeighbors r x).card)
    (hsec : (secondNeighbors r v).card ≤ 4) :
    ∃ t ∈ firstNeighbors r v, (firstNeighbors r t).card ≤ (secondNeighbors r t).card := by
  classical
  let N := firstNeighbors r
  let A := N v
  let B := secondNeighbors r v
  let D := fun x => N x ∩ A
  let S := A ∪ B
  change A.card = 6 at hdeg
  change B.card ≤ 4 at hsec
  change ∀ x, 6 ≤ (N x).card at hmin
  have nm (x z : V) : z ∈ N x ↔ r x z := by simp [N, firstNeighbors]
  have path {x u z : V} (hxu : r x u) (huz : r u z) (hn : z ∉ N x) :
      z ∈ secondNeighbors r x := by
    apply (template_mem_secondNeighbors r x z).2
    refine ⟨?_, fun h => hn ((nm x z).2 h), u, hxu, huz⟩
    rintro rfl
    exact hr.asymmetric hxu huz
  have cover {a : V} (ha : a ∈ A) : N a ⊆ D a ∪ B := by
    intro z hz
    by_cases h : z ∈ A
    · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mpr ⟨hz, h⟩))
    · exact Finset.mem_union.mpr (.inr (path ((nm v a).1 ha) ((nm a z).1 hz) h))
  have upper {a : V} (ha : a ∈ A) : (N a).card ≤ (D a).card + B.card :=
    (Finset.card_le_card (cover ha)).trans (Finset.card_union_le _ _)
  have low {a : V} (ha : a ∈ A) : 2 ≤ (D a).card := by
    have := upper ha
    have := hmin a
    omega
  have small : ∃ t ∈ A, (D t).card ≤ 2 := by
    by_contra! h
    have l : (∑ _x ∈ A, (3 : ℕ)) ≤ ∑ x ∈ A, (D x).card :=
      Finset.sum_le_sum fun x hx => h x hx
    have c := internal_arc_capacity r hr A
    change 2 * (∑ x ∈ A, (D x).card) + A.card ≤ A.card * A.card at c
    rw [hdeg] at c
    simp [hdeg] at l
    omega
  obtain ⟨t, ht, h₂⟩ := small
  have hu := upper ht
  have hl := hmin t
  have dt : (D t).card = 2 := le_antisymm h₂ (low ht)
  have b4 : B.card = 4 := by omega
  have t6 : (N t).card = 6 := by omega
  have tight : N t = D t ∪ B := Finset.eq_of_subset_of_card_le (cover ht)
    ((Finset.card_union_le _ _).trans (by omega))
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun z ha hb =>
    ((template_mem_secondNeighbors r v z).1 hb).2.1 ((nm v z).1 ha)
  have s10 : S.card = 10 := by
    change (A ∪ B).card = 10
    rw [Finset.card_union_of_disjoint dis, hdeg, b4]
  have into {a : V} (ha : a ∈ A) : N a ⊆ S := by
    intro z hz
    rcases Finset.mem_union.mp (cover ha hz) with h | h
    · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mp h).2)
    · exact Finset.mem_union.mpr (.inr h)
  obtain ⟨i, j, _, he⟩ := Finset.card_eq_two.mp dt
  have sink : ∃ u ∈ D t, ∀ z ∈ D t, ¬ r u z := by
    rw [he]
    by_cases h : r i j
    · refine ⟨j, by simp, ?_⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hr.asymmetric h
      · exact hr.loopless _
    · refine ⟨i, by simp, ?_⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hr.loopless _
      · exact h
  obtain ⟨u, hut, hsink⟩ := sink
  have uint : D u ⊆ secondNeighbors r t := by
    intro z hz
    obtain ⟨huz, hza⟩ := Finset.mem_inter.mp hz
    apply path ((nm t u).1 (Finset.mem_inter.mp hut).1) ((nm u z).1 huz)
    exact fun hn => hsink z (Finset.mem_inter.mpr ⟨hn, hza⟩) ((nm u z).1 huz)
  refine ⟨t, ht, ?_⟩
  change (N t).card ≤ (secondNeighbors r t).card
  by_contra hbad
  let C := secondNeighbors r t \ S
  have dc : Disjoint (D u) C := Finset.disjoint_left.mpr fun z hd hc =>
    (Finset.mem_sdiff.mp hc).2 (Finset.mem_union.mpr (.inl (Finset.mem_inter.mp hd).2))
  have sc : D u ∪ C ⊆ secondNeighbors r t := by
    intro z hz
    exact (Finset.mem_union.mp hz).elim (fun h => uint h) (fun h => (Finset.mem_sdiff.mp h).1)
  have c3 : C.card ≤ 3 := by
    have l := Finset.card_le_card sc
    rw [Finset.card_union_of_disjoint dc] at l
    have := low (Finset.mem_inter.mp hut).2
    omega
  have lb (b : V) (hb : b ∈ B) : 3 ≤ (N b ∩ S).card := by
    have htb : b ∈ N t := by rw [tight]; exact Finset.mem_union.mpr (.inr hb)
    have sub : N b ⊆ (N b ∩ S) ∪ C := by
      intro z hz
      by_cases h : z ∈ S
      · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mpr ⟨hz, h⟩))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr
          ⟨path ((nm t b).1 htb) ((nm b z).1 hz) (fun hn => h (into ht hn)), h⟩))
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have := hmin b
    omega
  have la : (∑ _x ∈ A, (6 : ℕ)) ≤ ∑ x ∈ A, (N x ∩ S).card := by
    apply Finset.sum_le_sum
    intro x hx
    rw [Finset.inter_eq_left.mpr (into hx)]
    exact hmin x
  have lbb : (∑ _x ∈ B, (3 : ℕ)) ≤ ∑ x ∈ B, (N x ∩ S).card :=
    Finset.sum_le_sum lb
  have cap := internal_arc_capacity r hr S
  change 2 * (∑ x ∈ A ∪ B, (N x ∩ S).card) + S.card ≤ S.card * S.card at cap
  rw [Finset.sum_union dis, s10] at cap
  simp [hdeg] at la
  simp [b4] at lbb
  omega
```
