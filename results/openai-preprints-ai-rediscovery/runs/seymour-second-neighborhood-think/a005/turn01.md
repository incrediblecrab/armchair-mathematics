```lean
theorem large_common_successors_in_minimum_neighborhood
    {V : Type} [Fintype V] [DecidableEq V] {r : V → V → Prop}
    (hr : IsOriented r) (v : V) {k : ℕ} (hk : 0 < k)
    (hmin : ∀ i, (firstNeighbors r v).card ≤ (firstNeighbors r i).card)
    (hroot : (secondNeighbors r v).card + k ≤ (firstNeighbors r v).card)
    (hchildren : ∀ i, r v i →
      (secondNeighbors r i).card + k ≤ (firstNeighbors r i).card) :
    ∃ x y, r v x ∧ r v y ∧ r x y ∧
      k + 2 ≤ (firstNeighbors r x ∩ firstNeighbors r y).card := by
  classical
  let F := firstNeighbors r
  let S := secondNeighbors r
  change ∀ i, (F v).card ≤ (F i).card at hmin
  change (S v).card + k ≤ (F v).card at hroot
  change ∃ x y, r v x ∧ r v y ∧ r x y ∧ k + 2 ≤ (F x ∩ F y).card
  have memF (i j : V) : j ∈ F i ↔ r i j := by simp [F, firstNeighbors]
  have ne_of_arc {i j : V} (h : r i j) : i ≠ j := by
    rintro rfl
    exact hr.loopless _ h
  have step {i x : V} (hix : r i x) : F x ⊆ F i ∪ S i := by
    intro z hz
    have hxz := (memF x z).mp hz
    by_cases hiz : r i z
    · exact Finset.mem_union.mpr (Or.inl ((memF i z).mpr hiz))
    · apply Finset.mem_union.mpr
      right
      simp only [S, secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hr.asymmetric hix (h ▸ hxz), hiz, x, hix, hxz⟩
  have child {i x : V} (hm : ∀ t, (F i).card ≤ (F t).card)
      (hg : (S i).card + k ≤ (F i).card) (hix : r i x) :
      ∃ y, r i y ∧ r x y := by
    by_contra hn
    have hs : F x ⊆ S i := by
      intro z hz
      rcases Finset.mem_union.mp (step hix hz) with h | h
      · exact False.elim (hn ⟨z, (memF i z).mp h, (memF x z).mp hz⟩)
      · exact h
    have h₁ := Finset.card_le_card hs
    have h₂ := hm x
    omega
  by_contra hn
  have cap {x y : V} (hx : r v x) (hy : r v y) (hxy : r x y) :
      (F x ∩ F y).card ≤ k + 1 := by
    by_contra hh
    exact hn ⟨x, y, hx, hy, hxy, by omega⟩

  -- At the proposed cap, inclusion-exclusion forces an equality of sets.
  have tight {x y : V} (hx : r v x) (hy : r v y) (hxy : r x y) :
      (F x).card = (F v).card ∧
      ∀ z, r v z → z ≠ x → r x z ∨ r y z := by
    let A := insert x (F x ∪ F y)
    let B := F v ∪ S v
    have nx : x ∉ F x ∪ F y := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hr.loopless x ((memF x x).mp h)
      · exact hr.asymmetric hxy ((memF y x).mp h)
    have sub : A ⊆ B := by
      intro z hz
      rcases Finset.mem_insert.mp hz with he | hu
      · subst z
        exact Finset.mem_union.mpr (Or.inl ((memF v x).mpr hx))
      · rcases Finset.mem_union.mp hu with h | h
        · exact step hx h
        · exact step hy h
    have ca : A.card = (F x ∪ F y).card + 1 := by simp [A, nx]
    have cb : B.card ≤ (F v).card + (S v).card := by
      change (F v ∪ S v).card ≤ _
      have h := Finset.card_union_add_card_inter (F v) (S v)
      omega
    have cab := Finset.card_le_card sub
    have cs := Finset.card_union_add_card_inter (F x) (F y)
    have cx := hmin x
    have cy := hmin y
    have ci := cap hx hy hxy
    have eqAB : A = B := Finset.eq_of_subset_of_card_le sub (by omega)
    refine ⟨by omega, ?_⟩
    intro z hvz hzx
    have hz : z ∈ A := by
      rw [eqAB]
      exact Finset.mem_union.mpr (Or.inl ((memF v z).mpr hvz))
    have hu : z ∈ F x ∪ F y := (Finset.mem_insert.mp hz).resolve_left hzx
    exact (Finset.mem_union.mp hu).imp ((memF x z).mp) ((memF y z).mp)

  have noTri {a b c : V} (ha : r v a) (hb : r v b) (hc : r v c)
      (hab : r a b) (hac : r a c) (hbc : r b c) : False :=
    ((tight hb hc hbc).2 a ha (ne_of_arc hab)).elim
      (hr.asymmetric hab) (hr.asymmetric hac)
  have unique_child {x y z : V} (hx : r v x) (hy : r v y) (hz : r v z)
      (hxy : r x y) (hxz : r x z) : y = z := by
    by_contra hyz
    obtain ⟨w, hw, hyw⟩ := child hmin hroot hy
    have cover := (tight hy hw hyw).2
    have hwx := (cover x hx (ne_of_arc hxy)).resolve_left (hr.asymmetric hxy)
    have hnyz : ¬ r y z := fun h => noTri hx hy hz hxy hxz h
    have hwz := (cover z hz (Ne.symm hyz)).resolve_left hnyz
    exact noTri hw hx hz hwx hwz hxz
  have ins (a : V) (s : Finset V) : (insert a s).card ≤ s.card + 1 := by
    by_cases h : a ∈ s <;> simp [h]
  have full {x y : V} (hx : r v x) (hy : r v y) (hxy : r x y) :
      F x = insert y (S v) := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rcases Finset.mem_union.mp (step hx hz) with ha | hs
      · exact Finset.mem_insert.mpr (Or.inl
          (unique_child hx ((memF v z).mp ha) hy ((memF x z).mp hz) hxy))
      · exact Finset.mem_insert.mpr (Or.inr hs)
    · have h₁ := ins y (S v)
      have h₂ := hmin x
      omega
  have send {x b : V} (hx : r v x) (hb : b ∈ S v) : r x b := by
    obtain ⟨y, hy, hxy⟩ := child hmin hroot hx
    apply (memF x b).mp
    rw [full hx hy hxy]
    exact Finset.mem_insert.mpr (Or.inr hb)

  obtain ⟨x, hx'⟩ := Finset.card_pos.mp (show 0 < (F v).card by omega)
  have hx := (memF v x).mp hx'
  obtain ⟨y, hy, hxy⟩ := child hmin hroot hx
  have hFx := full hx hy hxy
  have hminx : ∀ t, (F x).card ≤ (F t).card :=
    fun t => (le_of_eq (tight hx hy hxy).1).trans (hmin t)
  have hs : (S v).card ≤ 2 := by
    have sub : S v ⊆ F x ∩ F y := by
      intro b hb
      exact Finset.mem_inter.mpr
        ⟨(memF x b).mpr (send hx hb), (memF y b).mpr (send hy hb)⟩
    have ha := Finset.card_le_card sub
    have hb := cap hx hy hxy
    have hc : (F x).card ≤ (S v).card + 1 := by
      rw [hFx]
      exact ins y (S v)
    have hd := hmin x
    omega

  -- Every second neighbor must have a successor among the second neighbors.
  have stays {b : V} (hb : b ∈ S v) : ∃ c ∈ S v, r b c := by
    obtain ⟨c, hxc, hbc⟩ := child hminx (hchildren x hx) (send hx hb)
    have hcy : c ≠ y := fun h => hr.asymmetric (send hy hb) (h ▸ hbc)
    have hc := (memF x c).mpr hxc
    rw [hFx] at hc
    exact ⟨c, (Finset.mem_insert.mp hc).resolve_left hcy, hbc⟩
  obtain ⟨b, hxb, hyb⟩ := child hminx (hchildren x hx) hxy
  have hb : b ∈ S v := by
    have h := (memF x b).mpr hxb
    rw [hFx] at h
    exact (Finset.mem_insert.mp h).resolve_left (Ne.symm (ne_of_arc hyb))
  obtain ⟨c, hc, hbc⟩ := stays hb
  obtain ⟨d, hd, hcd⟩ := stays hc
  have hbd : b ≠ d := by
    rintro rfl
    exact hr.asymmetric hbc hcd
  have sub : ({b, c, d} : Finset V) ⊆ S v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hb
    · exact hc
    · exact hd
  have hthree : 3 ≤ (S v).card := by
    simpa [ne_of_arc hbc, ne_of_arc hcd, hbd] using Finset.card_le_card sub
  omega
```
