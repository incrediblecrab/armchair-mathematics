```lean
private noncomputable def ballSixArcs {V : Type} (r : V → V → Prop)
    (X Y : Finset V) : ℕ := by
  classical
  exact ∑ x ∈ X, ∑ y ∈ Y, if r x y then 1 else 0

private theorem ballSixRows {V : Type} [Fintype V] (r : V → V → Prop)
    (X Y : Finset V) [DecidableEq V] :
    (∑ x ∈ X, (firstNeighbors r x ∩ Y).card) = ballSixArcs r X Y := by
  classical
  unfold ballSixArcs
  apply Finset.sum_congr rfl
  intro x _
  have he : firstNeighbors r x ∩ Y = Y.filter (r x) := by
    ext y
    simp [firstNeighbors, and_comm]
  rw [he, Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem ballSixPairBudget {V : Type} [DecidableEq V]
    {r : V → V → Prop} (hr : IsOriented r) (X Y : Finset V) :
    ballSixArcs r X Y + ballSixArcs r Y X + (X ∩ Y).card ≤ X.card * Y.card := by
  classical
  let f (x y : V) : ℕ := if r x y then 1 else 0
  have hp (x y : V) : f x y + f y x + (if x = y then 1 else 0) ≤ 1 := by
    by_cases e : x = y
    · subst y
      simp [f, hr.loopless]
    · by_cases h : r x y
      · simp [f, h, hr.asymmetric h, e]
      · by_cases k : r y x <;> simp [f, h, k, e]
  have hs := Finset.sum_le_sum (s := X) (fun x _ =>
    Finset.sum_le_sum (s := Y) (fun y _ => hp x y))
  have hd : (∑ x ∈ X, ∑ y ∈ Y, if x = y then 1 else 0 : ℕ) = (X ∩ Y).card := by
    have he : X ∩ Y = X.filter (fun x => x ∈ Y) := by ext; simp
    rw [he, Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    simp
  have flip : (∑ x ∈ X, ∑ y ∈ Y, f y x) = ∑ y ∈ Y, ∑ x ∈ X, f y x :=
    Finset.sum_comm
  simp only [Finset.sum_add_distrib] at hs
  rw [flip, hd] at hs
  simpa [f, ballSixArcs, nsmul_eq_mul] using hs

theorem degreeSix_gapTwo_has_good {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r) (v : V)
    (hmin : ∀ z, 6 ≤ (firstNeighbors r z).card)
    (hv : (firstNeighbors r v).card = 6) (ht : (secondNeighbors r v).card = 4) :
    ∃ i ∈ firstNeighbors r v,
      (firstNeighbors r i).card ≤ (secondNeighbors r i).card := by
  classical
  let N := firstNeighbors r
  let A := N v
  let B := secondNeighbors r v
  have hA : A.card = 6 := hv
  have hB : B.card = 4 := ht
  have memN (i z : V) : z ∈ N i ↔ r i z := by simp [N, firstNeighbors]
  have outside {i j z : V} (hij : r i j) (hjz : r j z) (hout : z ∉ N i) :
      z ∈ secondNeighbors r i := by
    apply (template_mem_secondNeighbors r i z).2
    refine ⟨?_, fun h => hout ((memN i z).2 h), j, hij, hjz⟩
    rintro rfl
    exact hr.asymmetric hij hjz
  have split {i : V} (hi : i ∈ A) : N i ⊆ A ∪ B := by
    intro z hz
    by_cases h : z ∈ A
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (outside ((memN v i).1 hi) ((memN i z).1 hz) h)
  have size {i : V} (hi : i ∈ A) :
      (N i).card ≤ (N i ∩ A).card + (N i ∩ B).card := by
    have sub : N i ⊆ (N i ∩ A) ∪ (N i ∩ B) := by
      intro z hz
      rcases Finset.mem_union.mp (split hi hz) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, h⟩)
    exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have eint (X Y : Finset V) :
      (∑ x ∈ X, (N x ∩ Y).card) = ballSixArcs r X Y := ballSixRows r X Y
  have aa := ballSixPairBudget hr A A
  have ab := ballSixPairBudget hr A B
  have bb := ballSixPairBudget hr B B
  simp only [Finset.inter_self, hA, hB] at aa ab bb
  have sums := Finset.sum_le_sum (s := A) (fun i hi => (hmin i).trans (size hi))
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, eint, hA] at sums
  have inside {i : V} (hi : i ∈ A) : 2 ≤ (N i ∩ A).card := by
    have hbnd := Finset.card_le_card (Finset.inter_subset_right (s₁ := N i) (s₂ := B))
    have h := size hi
    have hm : 6 ≤ (N i).card := hmin i
    omega
  have small : ∃ i ∈ A, (N i ∩ A).card ≤ 2 := by
    by_contra! hn
    have hh := Finset.sum_le_sum (s := A) (fun i hi => show 3 ≤ (N i ∩ A).card from hn i hi)
    simp only [Finset.sum_const, nsmul_eq_mul, hA, eint] at hh
    omega
  have sparse : ∃ b ∈ B, (N b ∩ A).card + (N b ∩ B).card ≤ 2 := by
    by_contra! hn
    have hh := Finset.sum_le_sum (s := B) (fun b hb =>
      show 3 ≤ (N b ∩ A).card + (N b ∩ B).card from hn b hb)
    simp only [Finset.sum_const, nsmul_eq_mul, hB, Finset.sum_add_distrib, eint] at hh
    omega
  obtain ⟨i, hi, hsmall⟩ := small
  obtain ⟨b, hb, hsparse⟩ := sparse
  have hI : (N i ∩ A).card = 2 := le_antisymm hsmall (inside hi)
  have subB : N i ∩ B ⊆ B := Finset.inter_subset_right
  have hbnd := Finset.card_le_card subB
  have hsize := size hi
  have hm : 6 ≤ (N i).card := hmin i
  have six : (N i).card = 6 := by omega
  have eqB := Finset.eq_of_subset_of_card_le subB (show B.card ≤ (N i ∩ B).card by omega)
  have hib : r i b := (memN i b).1 (Finset.mem_inter.mp (eqB.symm ▸ hb)).1
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < (N i ∩ A).card by omega)
  have heq : ({x,y} : Finset V) = N i ∩ A := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · simp [hI, hxy]
  have child : ∃ j ∈ N i ∩ A, ∀ z ∈ N i ∩ A, ¬ r j z := by
    by_cases h : r x y
    · refine ⟨y, hy, ?_⟩
      intro z hz
      rw [← heq] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hr.asymmetric h
      · exact hr.loopless _
    · refine ⟨x, hx, ?_⟩
      intro z hz
      rw [← heq] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hr.loopless _
      · exact h
  obtain ⟨j, hj, hjmiss⟩ := child
  let X := N j ∩ A
  let Y := N b \ (A ∪ B)
  have capX : 2 ≤ X.card := inside (Finset.mem_inter.mp hj).2
  have capY : 4 ≤ Y.card := by
    have sub : N b ⊆ ((N b ∩ A) ∪ (N b ∩ B)) ∪ Y := by
      intro z hz
      by_cases h : z ∈ A ∪ B
      · apply Finset.mem_union_left
        rcases Finset.mem_union.mp h with ha | hb'
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, ha⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, hb'⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, h⟩)
    have h₁ := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have h₂ := Finset.card_union_le (N b ∩ A) (N b ∩ B)
    have h₃ : 6 ≤ (N b).card := hmin b
    omega
  have dis : Disjoint X Y := Finset.disjoint_left.mpr (by
    intro z hz hz'
    exact (Finset.mem_sdiff.mp hz').2 (Finset.mem_union_left _ (Finset.mem_inter.mp hz).2))
  have sub : X ∪ Y ⊆ secondNeighbors r i := by
    intro z hz
    rcases Finset.mem_union.mp hz with hx' | hy'
    · obtain ⟨hjz, hza⟩ := Finset.mem_inter.mp hx'
      refine outside ((memN i j).1 (Finset.mem_inter.mp hj).1) ((memN j z).1 hjz) ?_
      exact fun hz' => hjmiss z (Finset.mem_inter.mpr ⟨hz', hza⟩) ((memN j z).1 hjz)
    · obtain ⟨hbz, hout⟩ := Finset.mem_sdiff.mp hy'
      exact outside hib ((memN b z).1 hbz) (fun hz' => hout (split hi hz'))
  have total := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at total
  have good : (N i).card ≤ (secondNeighbors r i).card := by omega
  exact ⟨i, hi, good⟩
```
