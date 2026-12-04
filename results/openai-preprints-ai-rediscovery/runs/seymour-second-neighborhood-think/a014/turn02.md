```lean
namespace CriticalGapCensus

variable {V : Type} [Fintype V] [DecidableEq V] {r : V → V → Prop}

private theorem fm {i j : V} : j ∈ firstNeighbors r i ↔ r i j := by
  classical
  simp [firstNeighbors]

private theorem sm {i j : V} : j ∈ secondNeighbors r i ↔
    j ≠ i ∧ ¬ r i j ∧ ∃ a, r i a ∧ r a j := by
  classical
  simp [secondNeighbors]

private theorem via (hr : IsOriented r) {i a j : V}
    (hia : r i a) (haj : r a j) (hn : ¬ r i j) : j ∈ secondNeighbors r i := by
  apply sm.mpr
  refine ⟨?_, hn, a, hia, haj⟩
  rintro rfl
  exact hr.asymmetric hia haj

private theorem partition_card (A D : Finset V) :
    (A \ D).card + (A ∩ D).card = A.card := by
  have hd : Disjoint (A \ D) (A ∩ D) := Finset.disjoint_left.mpr
    (fun _ h h' => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp h').2)
  have he : (A \ D) ∪ (A ∩ D) = A := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [← Finset.card_union_of_disjoint hd, he]

attribute [local instance] Classical.propDecidable

private theorem sparse (hr : IsOriented r) (S : Finset V) (hs : S.Nonempty) :
    ∃ v ∈ S, 2 * (S.filter (fun u => r u v)).card < S.card := by
  classical
  let I (v : V) := S.filter fun u => r u v
  let O (v : V) := S.filter (r v)
  have cnt (p : V → Prop) [DecidablePred p] :
      (S.filter p).card = ∑ u ∈ S, if p u then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  have eqsum : ∑ v ∈ S, (I v).card = ∑ v ∈ S, (O v).card := by
    simp only [I, O, cnt]
    exact Finset.sum_comm
  obtain ⟨v, hv, hle⟩ : ∃ v ∈ S, (I v).card ≤ (O v).card := by
    by_contra! h
    obtain ⟨u, hu⟩ := hs
    have hh : ∑ j ∈ S, (O j).card < ∑ j ∈ S, (I j).card :=
      Finset.sum_lt_sum (fun j hj => (h j hj).le) ⟨u, hu, h u hu⟩
    omega
  have hd : Disjoint (I v) (O v) := Finset.disjoint_left.mpr
    (fun _ ha hb => hr.asymmetric (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
  have hsub : I v ∪ O v ⊆ S.erase v := by
    intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · obtain ⟨hS, he⟩ := Finset.mem_filter.mp h
      exact Finset.mem_erase.mpr ⟨fun e => hr.loopless v (e ▸ he), hS⟩
    · obtain ⟨hS, he⟩ := Finset.mem_filter.mp h
      exact Finset.mem_erase.mpr ⟨fun e => hr.loopless v (e ▸ he), hS⟩
  have hh := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem hv] at hh
  have hp := Finset.card_pos.mpr hs
  refine ⟨v, hv, ?_⟩
  change 2 * (I v).card < S.card
  omega

private theorem indegree_cut (hr : IsOriented r) (D : Finset V) (b : ℕ)
    (hin : ∀ x, b ≤ (D.filter fun u => r u x).card) (v : V) :
    (firstNeighbors r v ∩ D).card + 2 * b ≤ D.card + (secondNeighbors r v ∩ D).card := by
  classical
  let A := firstNeighbors r v ∩ D
  let T := secondNeighbors r v ∩ D
  let Z := D \ (A ∪ T)
  change A.card + 2 * b ≤ D.card + T.card
  have hd : Disjoint A T := Finset.disjoint_left.mpr (fun _ ha ht =>
    (sm.mp (Finset.mem_inter.mp ht).1).2.1 (fm.mp (Finset.mem_inter.mp ha).1))
  have hsub : A ∪ T ⊆ D := Finset.union_subset Finset.inter_subset_right
    Finset.inter_subset_right
  have size : Z.card + (A.card + T.card) = D.card := by
    have h := partition_card D (A ∪ T)
    rwa [Finset.inter_eq_right.mpr hsub, Finset.card_union_of_disjoint hd] at h
  by_cases hz : Z = ∅
  · have sub : (D.filter fun u => r u v) ⊆ T := by
      intro u hu
      obtain ⟨hud, huv⟩ := Finset.mem_filter.mp hu
      by_contra hut
      have hua : u ∉ A := fun ha => hr.asymmetric huv (fm.mp (Finset.mem_inter.mp ha).1)
      have huz : u ∈ Z := Finset.mem_sdiff.mpr
        ⟨hud, fun h => (Finset.mem_union.mp h).elim hua hut⟩
      simpa [hz] using huz
    have hb := (hin v).trans (Finset.card_le_card sub)
    simp only [hz, Finset.card_empty, zero_add] at size
    omega
  · obtain ⟨z, hzm, hlow⟩ := sparse hr Z (Finset.nonempty_iff_ne_empty.mpr hz)
    obtain ⟨hzd, hzn⟩ := Finset.mem_sdiff.mp hzm
    have sub : (D.filter fun u => r u z) ⊆ (Z.filter fun u => r u z) ∪ T := by
      intro u hu
      obtain ⟨hud, huz⟩ := Finset.mem_filter.mp hu
      by_cases hut : u ∈ T
      · exact Finset.mem_union_right _ hut
      · have hua : u ∉ A := by
          intro h
          have hvz : ¬ r v z := fun e => hzn (Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨fm.mpr e, hzd⟩))
          have hsec := via hr (fm.mp (Finset.mem_inter.mp h).1) huz hvz
          exact hzn (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hsec, hzd⟩))
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hud, fun h => (Finset.mem_union.mp h).elim hua hut⟩, huz⟩)
    have hb := (hin z).trans ((Finset.card_le_card sub).trans (Finset.card_union_le ..))
    omega

private theorem seven [Nonempty V] (hr : IsOriented r)
    (bad : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card) :
    7 ≤ Fintype.card V := by
  classical
  let rev (u v : V) := r v u
  have hor : IsOriented rev := ⟨hr.loopless, fun {_ _} h => hr.asymmetric h⟩
  obtain ⟨v, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun i => (firstNeighbors r i).card) Finset.univ_nonempty
  have hne := Finset.card_pos.mp (Nat.zero_lt_of_lt (bad v))
  obtain ⟨u, hu, hlow⟩ := sparse hor (firstNeighbors r v) hne
  change 2 * ((firstNeighbors r v).filter (r u)).card < (firstNeighbors r v).card at hlow
  have hh : ((firstNeighbors r v).filter (r u)).Nonempty := by
    by_contra hn
    have hsub : firstNeighbors r u ⊆ secondNeighbors r v := by
      intro j hj
      exact via hr (fm.mp hu) (fm.mp hj)
        (fun h => hn ⟨j, Finset.mem_filter.mpr ⟨fm.mpr h, fm.mp hj⟩⟩)
    exact (bad v).not_ge ((hmin u (Finset.mem_univ u)).trans (Finset.card_le_card hsub))
  have hp := Finset.card_pos.mpr hh
  obtain ⟨a, _, ha⟩ := sparse hor Finset.univ Finset.univ_nonempty
  have ha' : 2 * (firstNeighbors r a).card < Fintype.card V := by
    simpa [firstNeighbors, rev] using ha
  have h := hmin a (Finset.mem_univ a)
  omega

/-- At threshold `k ≥ 2`, a vertex-minimal counterexample has at least `k + 5`
vertices of gap at most `k`, unless every vertex already has gap at most `k`. -/
theorem critical_gap_census [Nonempty V] (r : V → V → Prop) (hr : IsOriented r)
    (bad : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card)
    (critical : ∀ K : Finset V, K.Nonempty → K ≠ Finset.univ →
      ∃ a : K, (firstNeighbors (fun i j : K => r i.val j.val) a).card ≤
        (secondNeighbors (fun i j : K => r i.val j.val) a).card)
    (k : ℕ) (hk : 2 ≤ k) :
    let D := Finset.univ.filter fun i =>
      (firstNeighbors r i).card ≤ (secondNeighbors r i).card + k
    7 ≤ D.card ∧ min (Fintype.card V) (k + 5) ≤ D.card := by
  classical
  let D := Finset.univ.filter fun i =>
    (firstNeighbors r i).card ≤ (secondNeighbors r i).card + k
  change 7 ≤ D.card ∧ min (Fintype.card V) (k + 5) ≤ D.card
  have escape (E : Finset V) (hE : E.Nonempty) (hc : ∃ x, x ∉ E) :
      ∃ i, i ∉ E ∧ (firstNeighbors r i).card + (secondNeighbors r i ∩ E).card ≤
        (secondNeighbors r i).card + (firstNeighbors r i ∩ E).card := by
    let K := Finset.univ \ E
    obtain ⟨x, hx⟩ := hc
    have hn : K.Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩
    have hprop : K ≠ Finset.univ := by
      obtain ⟨j, hj⟩ := hE
      intro he
      have h : j ∈ K := by rw [he]; exact Finset.mem_univ _
      exact (Finset.mem_sdiff.mp h).2 hj
    let s (i j : K) := r i.val j.val
    let e : (↥K) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    obtain ⟨a, ha⟩ := critical K hn hprop
    change (firstNeighbors s a).card ≤ (secondNeighbors s a).card at ha
    have hf : (firstNeighbors s a).map e = firstNeighbors r a.val \ E := by
      ext j
      constructor
      · intro h
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp h
        have hrel : r a.val z.val := (fm (r := s) (i := a) (j := z)).mp hz
        exact Finset.mem_sdiff.mpr ⟨fm.mpr hrel, (Finset.mem_sdiff.mp z.property).2⟩
      · intro h
        obtain ⟨hj, he⟩ := Finset.mem_sdiff.mp h
        let z : K := ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he⟩⟩
        have hrel : r a.val j := (fm (r := r) (i := a.val) (j := j)).mp hj
        have hz : z ∈ firstNeighbors s a := (fm (r := s) (i := a) (j := z)).mpr hrel
        exact Finset.mem_map.mpr ⟨z, hz, rfl⟩
    have hs : (secondNeighbors s a).map e ⊆ secondNeighbors r a.val \ E := by
      intro j hj
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hj
      obtain ⟨hne, hna, u, hau, huz⟩ := sm.mp hz
      exact Finset.mem_sdiff.mpr ⟨sm.mpr ⟨fun h => hne (Subtype.ext h), hna,
        u.val, hau, huz⟩, (Finset.mem_sdiff.mp z.property).2⟩
    have le : (firstNeighbors r a.val \ E).card ≤ (secondNeighbors r a.val \ E).card := by
      rw [← hf, Finset.card_map]
      exact ha.trans (by simpa only [Finset.card_map] using Finset.card_le_card hs)
    refine ⟨a.val, (Finset.mem_sdiff.mp a.property).2, ?_⟩
    have h₁ := partition_card (firstNeighbors r a.val) E
    have h₂ := partition_card (secondNeighbors r a.val) E
    omega
  have touched (i : V) (E : Finset V)
      (h : (firstNeighbors r i).card + (secondNeighbors r i ∩ E).card ≤
        (secondNeighbors r i).card + (firstNeighbors r i ∩ E).card) :
      (firstNeighbors r i ∩ E).Nonempty := by
    have := bad i
    exact Finset.card_pos.mp (by omega)
  have hin (x : V) : 2 ≤ (D.filter fun i => r i x).card := by
    obtain ⟨a, ham⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt (bad x))
    have hxa := fm.mp ham
    have hax : a ≠ x := fun e => hr.loopless x (e ▸ hxa)
    obtain ⟨p, hpout, hp⟩ := escape {x} (by simp) ⟨a, by simpa using hax⟩
    have hsmall : (firstNeighbors r p ∩ {x}).card ≤ 1 := by
      simpa using Finset.card_le_card
        (Finset.inter_subset_right : firstNeighbors r p ∩ {x} ⊆ {x})
    have hpD : p ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    obtain ⟨t, ht⟩ := touched p {x} hp
    obtain ⟨htf, htx⟩ := Finset.mem_inter.mp ht
    have hpx : r p x := (Finset.mem_singleton.mp htx) ▸ fm.mp htf
    let E : Finset V := {p, x}
    have hnp : a ≠ p := fun e => hr.asymmetric hpx (e ▸ hxa)
    obtain ⟨q, hqo, hq⟩ := escape E ⟨p, by simp [E]⟩ ⟨a, by simp [E, hnp, hax]⟩
    have hpair : p ≠ x := by simpa using hpout
    have hqsmall : (firstNeighbors r q ∩ E).card ≤ 2 := by
      simpa [E, hpair] using Finset.card_le_card
        (Finset.inter_subset_right : firstNeighbors r q ∩ E ⊆ E)
    have hqD : q ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hqx : r q x := by
      by_contra hno
      have sub : firstNeighbors r q ∩ E ⊆ {p} := by
        intro j hj
        obtain ⟨hf, he⟩ := Finset.mem_inter.mp hj
        rcases (show j = p ∨ j = x by simpa [E] using he) with h | h
        · exact Finset.mem_singleton.mpr h
        · subst j
          exact (hno (fm.mp hf)).elim
      obtain ⟨j, hj⟩ := touched q E hq
      have hjp := Finset.mem_singleton.mp (sub hj)
      have hqp : r q p := hjp ▸ fm.mp (Finset.mem_inter.mp hj).1
      have hsec : (secondNeighbors r q ∩ E).Nonempty :=
        ⟨x, Finset.mem_inter.mpr ⟨via hr hqp hpx hno, by simp [E]⟩⟩
      have hpos := Finset.card_pos.mpr hsec
      have hle : (firstNeighbors r q ∩ E).card ≤ 1 := by simpa using Finset.card_le_card sub
      have := bad q
      omega
    have hdiff : p ≠ q := by
      rintro rfl
      exact hqo (by simp [E])
    have sub : ({p, q} : Finset V) ⊆ D.filter (fun i => r i x) := by
      intro t ht
      rcases Finset.mem_insert.mp ht with he | he
      · subst t
        exact Finset.mem_filter.mpr ⟨hpD, hpx⟩
      · rw [Finset.mem_singleton.mp he]
        exact Finset.mem_filter.mpr ⟨hqD, hqx⟩
    simpa [hdiff] using Finset.card_le_card sub
  by_cases hfull : D = Finset.univ
  · simpa [hfull] using
      (show 7 ≤ Fintype.card V ∧ min (Fintype.card V) (k + 5) ≤ Fintype.card V from
        ⟨seven hr bad, min_le_left ..⟩)
  · have hne : D.Nonempty := by
      let x : V := Classical.choice ‹Nonempty V›
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (D.filter fun u => r u x).card by
        have := hin x
        omega)
      exact ⟨i, (Finset.mem_filter.mp hi).1⟩
    have hc : ∃ i, i ∉ D := by
      by_contra! h
      exact hfull (Finset.ext fun i => by simp [h i])
    obtain ⟨i, hio, hi⟩ := escape D hne hc
    have hgap : ¬ (firstNeighbors r i).card ≤ (secondNeighbors r i).card + k :=
      fun h => hio (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hbound := indegree_cut hr D 2 hin i
    have hsize : k + 5 ≤ D.card := by omega
    exact ⟨by omega, (min_le_right ..).trans hsize⟩

end CriticalGapCensus
```
