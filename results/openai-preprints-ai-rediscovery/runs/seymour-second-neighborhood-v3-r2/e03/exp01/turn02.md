```lean
theorem prefixBall_compression_bound {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r) (v : V) (d : ℕ)
    (hmin : ∀ x, d ≤ (firstNeighbors r x).card) :
    let N := firstNeighbors r
    let A := N v
    let B := secondNeighbors r v
    let S := A ∪ B
    let D := fun x => N x ∩ S
    let I := fun a => ((D a).biUnion D) \ D a
    ∀ a ∈ A, D a = N a ∧ I a = secondNeighbors r a ∩ S ∧
      (I a).card + (D a ∩ B).sup (fun b => d - (D b).card) ≤
        (secondNeighbors r a).card := by
  classical
  intro N A B S D I
  have nm (x z : V) : z ∈ N x ↔ r x z := by simp [N, firstNeighbors]
  have path {x u z : V} (hxu : u ∈ N x) (huz : z ∈ N u) (hn : z ∉ N x) :
      z ∈ secondNeighbors r x := by
    have e := (nm x u).1 hxu
    have f := (nm u z).1 huz
    refine (template_mem_secondNeighbors r x z).2 ⟨?_, fun h => hn ((nm x z).2 h),
      u, e, f⟩
    rintro rfl
    exact hr.asymmetric e f
  have closed {a : V} (ha : a ∈ A) : N a ⊆ S := by
    intro z hz
    by_cases h : z ∈ A
    · exact Finset.mem_union.mpr (.inl h)
    · exact Finset.mem_union.mpr (.inr (path ha hz h))
  intro a ha
  have hD : D a = N a := Finset.inter_eq_left.mpr (closed ha)
  have hI : I a = secondNeighbors r a ∩ S := by
    ext z
    constructor
    · intro hz
      obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨u, hau, huz⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨huz', hzS⟩ := Finset.mem_inter.mp huz
      exact Finset.mem_inter.mpr
        ⟨path (hD ▸ hau) huz' (fun h => hn (Finset.mem_inter.mpr ⟨h, hzS⟩)), hzS⟩
    · intro hz
      obtain ⟨ht, hzS⟩ := Finset.mem_inter.mp hz
      obtain ⟨_, hn, u, hau, huz⟩ := (template_mem_secondNeighbors r a z).1 ht
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_biUnion.mpr ⟨u, ?_, Finset.mem_inter.mpr ⟨(nm u z).2 huz, hzS⟩⟩,
        fun h => hn ((nm a z).1 (Finset.mem_inter.mp h).1)⟩
      rw [hD]
      exact (nm a u).2 hau
  refine ⟨hD, hI, ?_⟩
  have inside : I a ⊆ secondNeighbors r a := by
    rw [hI]
    exact Finset.inter_subset_left
  have hbase := Finset.card_le_card inside
  have hmax : (D a ∩ B).sup (fun b => d - (D b).card) ≤
      (secondNeighbors r a).card - (I a).card := by
    apply Finset.sup_le
    intro b hb
    have hab : b ∈ N a := (Finset.mem_inter.mp (Finset.mem_inter.mp hb).1).1
    let E := N b \ S
    have split : N b ⊆ D b ∪ E := by
      intro z hz
      by_cases h : z ∈ S
      · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mpr ⟨hz, h⟩))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨hz, h⟩))
    have cover := (Finset.card_le_card split).trans (Finset.card_union_le _ _)
    have hdeg : d ≤ (N b).card := hmin b
    have outside : E ⊆ secondNeighbors r a := by
      intro z hz
      obtain ⟨hbz, hn⟩ := Finset.mem_sdiff.mp hz
      exact path hab hbz (fun h => hn (closed ha h))
    have dis : Disjoint (I a) E := by
      apply Finset.disjoint_left.mpr
      intro z hi he
      rw [hI] at hi
      exact (Finset.mem_sdiff.mp he).2 (Finset.mem_inter.mp hi).2
    have both : I a ∪ E ⊆ secondNeighbors r a := Finset.union_subset inside outside
    have bound := Finset.card_le_card both
    rw [Finset.card_union_of_disjoint dis] at bound
    omega
  omega
```
