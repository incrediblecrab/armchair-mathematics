```lean
theorem book_bound_at_minimum_outdegree
    {V : Type} [Fintype V] [DecidableEq V] {r : V → V → Prop}
    (hr : IsOriented r) (v : V) {k b : ℕ} (hk : 0 < k)
    (hmin : ∀ x, (firstNeighbors r v).card ≤ (firstNeighbors r x).card)
    (hgap : (secondNeighbors r v).card + k ≤ (firstNeighbors r v).card)
    (hfirst : ∀ x, r v x →
      (firstNeighbors r v ∩ firstNeighbors r x).card ≤ b)
    (hinside : ∀ x y, r v x → r v y → r x y →
      (firstNeighbors r x ∩ firstNeighbors r y).card ≤ b) :
    (firstNeighbors r v).card + k + 1 ≤ 3 * b := by
  classical
  let F := firstNeighbors r
  let A := F v
  let B := secondNeighbors r v
  let D (x : V) := A ∩ F x
  let I (y : V) := A.filter (fun x => r x y)
  change ∀ x, A.card ≤ (F x).card at hmin
  change B.card + k ≤ A.card at hgap
  change A.card + k + 1 ≤ 3 * b
  have memF (x y : V) : y ∈ F x ↔ r x y := by simp [F, firstNeighbors]
  have memA (x : V) : x ∈ A ↔ r v x := memF v x
  have memD (x y : V) : y ∈ D x ↔ y ∈ A ∧ r x y := by
    simp only [D, Finset.mem_inter, memF]
  have step {x : V} (hx : x ∈ A) : F x ⊆ A ∪ B := by
    intro z hz
    by_cases h : z ∈ A
    · exact Finset.mem_union.mpr (Or.inl h)
    · apply Finset.mem_union.mpr
      right
      simp only [B, secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      have hvx := (memA x).mp hx
      have hxz := (memF x z).mp hz
      exact ⟨fun e => hr.asymmetric hvx (e ▸ hxz), fun hvz => h ((memA z).mpr hvz),
        x, hvx, hxz⟩
  have internal (x : V) (hx : x ∈ A) : (D x).Nonempty := by
    by_contra hn
    have hsub : F x ⊆ B := by
      intro z hz
      exact (Finset.mem_union.mp (step hx hz)).resolve_left
        (fun ha => hn ⟨z, Finset.mem_inter.mpr ⟨ha, hz⟩⟩)
    have h₁ := Finset.card_le_card hsub
    have h₂ := hmin x
    omega
  by_contra hn
  -- Equality in the union bound would make every internal outdegree b
  -- and make the internal outneighborhood of every vertex independent.
  have tight {x y : V} (hx : x ∈ A) (hy : y ∈ A) (hxy : r x y) :
      (D x).card = b ∧ (D y).card = b ∧
      D x ∩ D y = ∅ ∧ A.card + k = 3 * b := by
    have hsub : A ∪ (F x ∪ F y) ⊆ A ∪ B := by
      intro z hz
      rcases Finset.mem_union.mp hz with ha | hu
      · exact Finset.mem_union.mpr (Or.inl ha)
      · exact (Finset.mem_union.mp hu).elim (fun h => step hx h) (fun h => step hy h)
    have hd : A ∩ (F x ∪ F y) = D x ∪ D y := by
      ext z
      simp only [D, Finset.mem_inter, Finset.mem_union]
      tauto
    have c₀ := Finset.card_le_card hsub
    have c₁ := Finset.card_union_add_card_inter A (F x ∪ F y)
    rw [hd] at c₁
    have c₂ := Finset.card_union_add_card_inter (F x) (F y)
    have c₃ := Finset.card_union_add_card_inter (D x) (D y)
    have c₄ := Finset.card_union_add_card_inter A B
    have dx : (D x).card ≤ b := hfirst x ((memA x).mp hx)
    have dy : (D y).card ≤ b := hfirst y ((memA y).mp hy)
    have dxy : (F x ∩ F y).card ≤ b :=
      hinside x y ((memA x).mp hx) ((memA y).mp hy) hxy
    have mx := hmin x
    have my := hmin y
    have hz : (D x ∩ D y).card = 0 := by omega
    exact ⟨by omega, by omega, Finset.card_eq_zero.mp hz, by omega⟩
  have deg (x : V) (hx : x ∈ A) : (D x).card = b := by
    obtain ⟨y, hy⟩ := internal x hx
    obtain ⟨ha, hxy⟩ := (memD x y).mp hy
    exact (tight hx ha hxy).1
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hb : 0 < b := (deg a ha) ▸ Finset.card_pos.mpr (internal a ha)
  have cnt (p : V → Prop) [DecidablePred p] :
      (A.filter p).card = ∑ j ∈ A, if p j then (1 : ℕ) else 0 := by
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have out (i : V) : D i = A.filter (r i) := by
    ext j
    simp only [memD, Finset.mem_filter]
  have balance : (∑ j ∈ A, (I j).card) = ∑ i ∈ A, (D i).card := by
    calc
      _ = ∑ j ∈ A, ∑ i ∈ A, if r i j then (1 : ℕ) else 0 :=
        Finset.sum_congr rfl fun j _ => cnt (fun i => r i j)
      _ = ∑ i ∈ A, ∑ j ∈ A, if r i j then (1 : ℕ) else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => by rw [out, cnt]
  obtain ⟨y, hy, hlarge⟩ : ∃ y ∈ A, b ≤ (I y).card := by
    by_contra! h
    have hlt (i : V) (hi : i ∈ A) : (I i).card < (D i).card := by
      rw [deg i hi]
      exact h i hi
    exact (Finset.sum_lt_sum (fun i hi => (hlt i hi).le) ⟨a, ha, hlt a ha⟩).ne balance
  obtain ⟨x, hxi⟩ := Finset.card_pos.mp (lt_of_lt_of_le hb hlarge)
  obtain ⟨hx, hxy⟩ := Finset.mem_filter.mp hxi
  have ht := tight hx hy hxy
  -- D x, D y and the predecessors of y are three disjoint sets in A.
  have dis : (D x ∪ D y) ∩ I y = ∅ := by
    ext z
    constructor
    · intro hz
      exfalso
      obtain ⟨hu, hi⟩ := Finset.mem_inter.mp hz
      obtain ⟨hzA, hzy⟩ := Finset.mem_filter.mp hi
      rcases Finset.mem_union.mp hu with h | h
      · have hxz := ((memD x z).mp h).2
        have hempty := (tight hx hzA hxz).2.2.1
        have hm : y ∈ D x ∩ D z :=
          Finset.mem_inter.mpr ⟨(memD x y).mpr ⟨hy, hxy⟩, (memD z y).mpr ⟨hy, hzy⟩⟩
        simpa [hempty] using hm
      · exact hr.asymmetric hzy (((memD y z).mp h).2)
    · simp
  have hsub : (D x ∪ D y) ∪ I y ⊆ A := by
    intro z hz
    rcases Finset.mem_union.mp hz with hu | hi
    · exact (Finset.mem_union.mp hu).elim
        (fun h => ((memD x z).mp h).1) (fun h => ((memD y z).mp h).1)
    · exact (Finset.mem_filter.mp hi).1
  have cu := Finset.card_union_add_card_inter (D x) (D y)
  have ci := Finset.card_union_add_card_inter (D x ∪ D y) (I y)
  rw [ht.2.2.1] at cu
  rw [dis] at ci
  simp only [Finset.card_empty, Nat.add_zero] at cu ci
  have hle := Finset.card_le_card hsub
  obtain ⟨dx, dy, _, he⟩ := ht
  omega
```
