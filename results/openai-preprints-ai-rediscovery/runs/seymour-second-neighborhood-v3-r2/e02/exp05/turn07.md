```lean
private theorem fiveSet_arc_bound {V : Type} [Fintype V] [DecidableEq V]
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
    _ = _ := by simp

theorem five_small_exit_forces_strict_good {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r)
    (hmin : ∀ x, 6 ≤ (firstNeighbors r x).card)
    (B : Finset V) (hb : B.card = 5)
    (hsmall : ((B.biUnion (firstNeighbors r)) \ B).card ≤ 4) :
    ∀ b ∈ B, (firstNeighbors r b).card < (secondNeighbors r b).card := by
  classical
  let N := firstNeighbors r
  let I := fun x => N x ∩ B
  let C := (B.biUnion N) \ B
  change C.card ≤ 4 at hsmall
  change ∀ x, 6 ≤ (N x).card at hmin
  have nm (x z : V) : z ∈ N x ↔ r x z := by simp [N, firstNeighbors]
  have path {x u z : V} (hxu : r x u) (huz : r u z) (hn : z ∉ N x) :
      z ∈ secondNeighbors r x := by
    apply (template_mem_secondNeighbors r x z).2
    refine ⟨?_, fun h => hn ((nm x z).2 h), u, hxu, huz⟩
    rintro rfl
    exact hr.asymmetric hxu huz
  have sub {b : V} (h : b ∈ B) : N b ⊆ I b ∪ C := by
    intro z hz
    by_cases hzB : z ∈ B
    · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mpr ⟨hz, hzB⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨b, h, hz⟩, hzB⟩))
  have upper {b : V} (h : b ∈ B) : (N b).card ≤ (I b).card + C.card :=
    (Finset.card_le_card (sub h)).trans (Finset.card_union_le _ _)
  have low {b : V} (h : b ∈ B) : 2 ≤ (I b).card := by
    have := upper h
    have := hmin b
    omega
  have cap := fiveSet_arc_bound r hr B
  change 2 * (∑ x ∈ B, (I x).card) + B.card ≤ B.card * B.card at cap
  rw [hb] at cap
  have two {b : V} (h : b ∈ B) : (I b).card = 2 := by
    have hl := low h
    by_contra hn
    have gt : 2 < (I b).card := by omega
    have hs : (∑ _x ∈ B, (2 : ℕ)) < ∑ x ∈ B, (I x).card :=
      Finset.sum_lt_sum (fun x hx => low hx) ⟨b, h, gt⟩
    simp [hb] at hs
    omega
  have full {b : V} (h : b ∈ B) : N b = I b ∪ C := by
    have := two h
    have := hmin b
    exact Finset.eq_of_subset_of_card_le (sub h) ((Finset.card_union_le _ _).trans (by omega))
  have covers {b : V} (h : b ∈ B) : C ⊆ N b := by
    rw [full h]
    exact fun _ hz => Finset.mem_union.mpr (.inr hz)
  intro b hB
  change (N b).card < (secondNeighbors r b).card
  have ib := two hB
  have up := upper hB
  have lb := hmin b
  have c4 : C.card = 4 := by omega
  let J := fun x => N x ∩ C
  have hex : ∃ c ∈ C, (J c).card ≤ 1 := by
    by_contra! h
    have lo : (∑ _x ∈ C, (2 : ℕ)) ≤ ∑ x ∈ C, (J x).card :=
      Finset.sum_le_sum fun x hx => h x hx
    have hi := fiveSet_arc_bound r hr C
    change 2 * (∑ x ∈ C, (J x).card) + C.card ≤ C.card * C.card at hi
    rw [c4] at hi
    simp [c4] at lo
    omega
  obtain ⟨c, hc, hc1⟩ := hex
  have out5 : 5 ≤ (N c \ C).card := by
    have sp : N c ⊆ J c ∪ (N c \ C) := by
      intro z hz
      by_cases h : z ∈ C
      · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mpr ⟨hz, h⟩))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨hz, h⟩))
    have := (Finset.card_le_card sp).trans (Finset.card_union_le _ _)
    have := hmin c
    omega
  have away {z : V} (hz : z ∈ N c) : z ∉ B :=
    fun h => hr.asymmetric ((nm c z).1 hz) ((nm z c).1 (covers h hc))
  have extSub : N c \ C ⊆ secondNeighbors r b := by
    intro z hz
    obtain ⟨hn, ho⟩ := Finset.mem_sdiff.mp hz
    apply path ((nm b c).1 (covers hB hc)) ((nm c z).1 hn)
    rw [full hB]
    exact fun h => (Finset.mem_union.mp h).elim
      (fun hi => away hn (Finset.mem_inter.mp hi).2) ho
  obtain ⟨i, j, _, he⟩ := Finset.card_eq_two.mp ib
  have sink : ∃ u ∈ I b, ∀ z ∈ I b, ¬ r u z := by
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
  obtain ⟨u, hu, hsink⟩ := sink
  have intSub : I u ⊆ secondNeighbors r b := by
    intro z hz
    obtain ⟨huz, hzB⟩ := Finset.mem_inter.mp hz
    apply path ((nm b u).1 (Finset.mem_inter.mp hu).1) ((nm u z).1 huz)
    exact fun hn => hsink z (Finset.mem_inter.mpr ⟨hn, hzB⟩) ((nm u z).1 huz)
  have dis : Disjoint (I u) (N c \ C) :=
    Finset.disjoint_left.mpr fun z hi ho =>
      away (Finset.mem_sdiff.mp ho).1 (Finset.mem_inter.mp hi).2
  have both : I u ∪ (N c \ C) ⊆ secondNeighbors r b := by
    intro z hz
    exact (Finset.mem_union.mp hz).elim (fun h => intSub h) (fun h => extSub h)
  have hbound := Finset.card_le_card both
  rw [Finset.card_union_of_disjoint dis, two (Finset.mem_inter.mp hu).2] at hbound
  omega
```
