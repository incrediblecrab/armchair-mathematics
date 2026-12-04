```lean
/-- Finite local obstruction for a bad minimum-outdegree vertex whose children
are all bad. Only `d` first-layer slots and `d - 1` second-layer slots are
needed. The last inequality charges a child for the successors of `t` outside
the represented ball, without counting any of its internal second neighbors twice. -/
set_option maxHeartbeats 1000000 in
theorem finite_core_of_bad_minimum {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r) (v : V) (d : ℕ)
    (hdeg : (firstNeighbors r v).card = d)
    (hmin : ∀ u, d ≤ (firstNeighbors r u).card)
    (hroot : (secondNeighbors r v).card < d)
    (hchild : ∀ u ∈ firstNeighbors r v,
      (secondNeighbors r u).card < (firstNeighbors r u).card) :
    ∃ N : (Fin d ⊕ Fin (d - 1)) → Finset (Fin d ⊕ Fin (d - 1)),
      (∀ x y, y ∈ N x → x ∉ N y) ∧
      ∀ i : Fin d,
        let F := N (Sum.inl i)
        let S := F.biUnion N \ F
        d ≤ F.card ∧ S.card < F.card ∧
          ∀ t ∈ F, S.card + d < F.card + (N t).card := by
  classical
  let A := firstNeighbors r v
  let B := secondNeighbors r v
  let X := Fin d ⊕ Fin (d - 1)
  have hA : A.card = d := hdeg
  have hB : B.card < d := hroot
  let f : Fin d ≃ ↥A := Fintype.equivOfCardEq (by simpa using hA.symm)
  let g : Fin B.card ≃ ↥B := Fintype.equivOfCardEq (by simp)
  let live : X → Prop := Sum.elim (fun _ => True) (fun j => j.val < B.card)
  let p : X → V := Sum.elim (fun i => (f i).val)
    (fun j => if h : j.val < B.card then (g ⟨j.val, h⟩).val else v)
  have fm {x y : V} : y ∈ firstNeighbors r x ↔ r x y := by simp [firstNeighbors]
  have sm {x y : V} : y ∈ secondNeighbors r x ↔
      y ≠ x ∧ ¬ r x y ∧ ∃ k, r x k ∧ r k y := by simp [secondNeighbors]
  have pA (i : Fin d) : r v (p (.inl i)) := fm.mp (f i).property
  have pg (j : Fin (d - 1)) (hj : j.val < B.card) :
      p (.inr j) = (g ⟨j.val, hj⟩).val := dif_pos hj
  have pB (j : Fin (d - 1)) (hj : j.val < B.card) : ¬ r v (p (.inr j)) := by
    rw [pg j hj]
    exact (sm.mp (g ⟨j.val, hj⟩).property).2.1
  have inj {x y : X} (hx : live x) (hy : live y) (he : p x = p y) : x = y := by
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (f.injective (Subtype.ext he))
      | inr j => exact (pB j hy (by rw [← he]; exact pA i)).elim
    | inr i =>
      cases y with
      | inl j => exact (pB i hx (by rw [he]; exact pA j)).elim
      | inr j =>
        rw [pg i hx, pg j hy] at he
        have e : (⟨i.val, hx⟩ : Fin B.card) = ⟨j.val, hy⟩ :=
          g.injective (Subtype.ext he)
        exact congrArg Sum.inr (Fin.ext (congrArg Fin.val e))
  have represent (z : V) (hz : z ∈ A ∨ z ∈ B) : ∃ q : X, live q ∧ p q = z := by
    rcases hz with h | h
    · refine ⟨.inl (f.symm ⟨z, h⟩), trivial, ?_⟩
      exact congrArg Subtype.val (f.apply_symm_apply ⟨z, h⟩)
    · let k := g.symm ⟨z, h⟩
      have hk : k.val < B.card := k.isLt
      let j : Fin (d - 1) := ⟨k.val, by omega⟩
      have hj : j.val < B.card := hk
      refine ⟨.inr j, hj, ?_⟩
      rw [pg j hj]
      exact congrArg Subtype.val (g.apply_symm_apply ⟨z, h⟩)
  let N (x : X) := Finset.univ.filter fun y : X => live x ∧ live y ∧ r (p x) (p y)
  have edge {x y : X} : y ∈ N x ↔ live x ∧ live y ∧ r (p x) (p y) := by simp [N]
  have count {s : Finset X} (hs : ∀ q ∈ s, live q) : (s.image p).card = s.card := by
    have h : Set.InjOn p (↑s : Set X) :=
      fun _ hx _ hy e => inj (hs _ hx) (hs _ hy) e
    exact Finset.card_image_iff.mpr h
  have liveN (x : X) : ∀ q ∈ N x, live q := fun _ h => (edge.mp h).2.1
  have subN (x : X) : (N x).image p ⊆ firstNeighbors r (p x) := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    exact fm.mpr (edge.mp hq).2.2
  refine ⟨N, fun x y h k => hr.asymmetric (edge.mp h).2.2 (edge.mp k).2.2, ?_⟩
  intro i
  let a : X := Sum.inl i
  let S := (N a).biUnion N \ N a
  change d ≤ (N a).card ∧ S.card < (N a).card ∧
    ∀ t ∈ N a, S.card + d < (N a).card + (N t).card
  have ha : live a := trivial
  have full : (N a).image p = firstNeighbors r (p a) := by
    refine le_antisymm (subN a) ?_
    intro z hz
    have haz := fm.mp hz
    have ball : z ∈ A ∨ z ∈ B := by
      by_cases h : r v z
      · exact Or.inl (fm.mpr h)
      · have hn : z ≠ v := fun e => hr.asymmetric (pA i) (e ▸ haz)
        exact Or.inr (sm.mpr ⟨hn, h, p a, pA i, haz⟩)
    obtain ⟨q, hq, e⟩ := represent z ball
    exact Finset.mem_image.mpr ⟨q, edge.mpr ⟨ha, hq, by rwa [e]⟩, e⟩
  have ca : (N a).card = (firstNeighbors r (p a)).card := by
    rw [← full, count (liveN a)]
  have liveS : ∀ q ∈ S, live q := by
    intro q hq
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hq).1
    exact liveN k q hk
  have subS : S.image p ⊆ secondNeighbors r (p a) := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hpath, hn⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨k, hak, hkq⟩ := Finset.mem_biUnion.mp hpath
    have e₁ := (edge.mp hak).2.2
    have e₂ := (edge.mp hkq).2.2
    exact sm.mpr ⟨fun e => hr.asymmetric e₁ (e ▸ e₂),
      fun h => hn (edge.mpr ⟨ha, liveS q hq, h⟩), p k, e₁, e₂⟩
  have hle := Finset.card_le_card subS
  rw [count liveS] at hle
  have gap : (secondNeighbors r (p a)).card < (N a).card := by
    rw [ca]
    exact hchild _ (fm.mpr (pA i))
  refine ⟨by rw [ca]; exact hmin _, lt_of_le_of_lt hle gap, ?_⟩
  intro t ht
  have rest : firstNeighbors r (p t) \ (N t).image p ⊆
      secondNeighbors r (p a) \ S.image p := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_sdiff.mp hz
    have htz := fm.mp hz₁
    have outside (q : X) (hq : live q) : p q ≠ z := by
      intro e
      exact hz₂ (Finset.mem_image.mpr
        ⟨q, edge.mpr ⟨liveN a t ht, hq, by rwa [e]⟩, e⟩)
    refine Finset.mem_sdiff.mpr ⟨sm.mpr ⟨(outside a ha).symm, ?_, p t,
      (edge.mp ht).2.2, htz⟩, ?_⟩
    · intro h
      have hm : z ∈ (N a).image p := by rw [full]; exact fm.mpr h
      obtain ⟨q, hq, e⟩ := Finset.mem_image.mp hm
      exact outside q (liveN a q hq) e
    · intro h
      obtain ⟨q, hq, e⟩ := Finset.mem_image.mp h
      exact outside q (liveS q hq) e
  have hc := Finset.card_le_card rest
  rw [Finset.card_sdiff_of_subset (subN t), Finset.card_sdiff_of_subset subS,
    count (liveN t), count liveS] at hc
  have htmin := hmin (p t)
  omega
```
