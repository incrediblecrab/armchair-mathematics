```lean
def HasTwoLayerProfile (d t : ℕ) : Prop :=
  ∃ (N : (Fin d ⊕ Fin t) → Finset (Fin d ⊕ Fin t))
    (m : Finset (Fin t) → Fin (2 * (d + t) + 1)),
    let reach (S : Finset (Fin d ⊕ Fin t)) :=
      (S ∪ S.biUnion N).card +
        ∑ L : Finset (Fin t),
          if ∃ b ∈ L, (Sum.inr b : Fin d ⊕ Fin t) ∈ S then (m L).val else 0
    (∀ i j, j ∈ N i → i ∉ N j) ∧
    (∀ b : Fin t, ∃ a : Fin d, Sum.inr b ∈ N (Sum.inl a)) ∧
    (∀ j, d < reach {j}) ∧
    ∀ a : Fin d,
      reach (N (Sum.inl a)) < 2 * (N (Sum.inl a)).card ∧
      ∀ S ⊂ N (Sum.inl a), 2 * S.card ≤ reach S

set_option maxHeartbeats 0 in
theorem two_layer_profile_of_arc_critical {V : Type} [Fintype V]
    {r : V → V → Prop} (hr : IsOriented r) {d t : ℕ}
    (hmin : ∀ i, d ≤ (firstNeighbors r i).card)
    (hbad : ∀ i, (secondNeighbors r i).card < (firstNeighbors r i).card)
    (critical : ∀ q : V → V → Prop, (∀ i j, q i j → r i j) →
      (∃ i j, r i j ∧ ¬ q i j) →
      ∃ i, (firstNeighbors q i).card ≤ (secondNeighbors q i).card)
    (v : V) (hd : (firstNeighbors r v).card = d)
    (ht : (secondNeighbors r v).card = t) : HasTwoLayerProfile d t := by
  classical
  let F := firstNeighbors r
  let ball (S : Finset V) := S ∪ S.biUnion F
  have memF (i j : V) : j ∈ F i ↔ r i j := by simp [F, firstNeighbors]
  have dis (q : V → V → Prop) (i : V) :
      Disjoint (firstNeighbors q i) (secondNeighbors q i) := by
    apply Finset.disjoint_left.mpr
    intro j hj hs
    simp only [firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact hs.2.1 hj
  have ball_eq (i : V) : ball (F i) = F i ∪ secondNeighbors r i := by
    ext z
    simp only [ball, Finset.mem_union, Finset.mem_biUnion, memF, secondNeighbors,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨a, ha, hz⟩)
      · exact Or.inl h
      · by_cases h : r i z
        · exact Or.inl h
        · exact Or.inr ⟨fun he => hr.asymmetric ha (by simpa only [he] using hz),
            h, a, ha, hz⟩
    · rintro (h | ⟨_, _, h⟩)
      · exact Or.inl h
      · exact Or.inr h
  have small (i : V) : (ball (F i)).card < 2 * (F i).card := by
    rw [ball_eq, Finset.card_union_of_disjoint (dis r i)]
    have hh : (secondNeighbors r i).card < (F i).card := hbad i
    omega
  have step {i j : V} (h : j ∈ F i) : F j ⊆ ball (F i) := fun _ hz =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, h, hz⟩)
  have prune (i : V) (S : Finset V) (hS : S ⊂ F i) : 2 * S.card ≤ (ball S).card := by
    let q (a b : V) := r a b ∧ (a = i → b ∈ S)
    have hlt : S < F i := hS
    have hdel : ∃ a b, r a b ∧ ¬ q a b := by
      by_contra! hn
      apply hlt.not_ge
      intro b hb
      exact (hn i b ((memF i b).mp hb)).2 rfl
    obtain ⟨w, hw⟩ := critical q (fun _ _ h => h.1) hdel
    have hwi : w = i := by
      by_contra h
      have hf : firstNeighbors q w = F w := by ext z; simp [q, F, firstNeighbors, h]
      have hs : secondNeighbors q w ⊆ secondNeighbors r w := by
        intro z hz
        simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        obtain ⟨hne, hn, u, hu, huz⟩ := hz
        exact ⟨hne, fun he => hn ⟨he, fun hi => (h hi).elim⟩, u, hu.1, huz.1⟩
      rw [hf] at hw
      exact (hbad w).not_ge (hw.trans (Finset.card_le_card hs))
    subst w
    have hf : firstNeighbors q i = S := by
      ext z
      simp only [firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2 rfl, fun h => ⟨(memF i z).mp (hlt.le h), fun _ => h⟩⟩
    have hs : firstNeighbors q i ∪ secondNeighbors q i ⊆ ball S := by
      intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · exact Finset.mem_union_left _ (hf ▸ h)
      · obtain ⟨_, _, u, hu, huz⟩ :
            z ≠ i ∧ ¬ q i z ∧ ∃ u, q i u ∧ q u z := by simpa [secondNeighbors] using h
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨u, hu.2 rfl, (memF u z).mpr huz.1⟩)
    have hh := Finset.card_le_card hs
    rw [Finset.card_union_of_disjoint (dis q i), hf] at hh
    rw [hf] at hw
    omega

  let A := F v
  let B := secondNeighbors r v
  let K := A ∪ B
  have hA : A.card = d := hd
  have hB : B.card = t := ht
  have hk : K.card = d + t := by
    change (A ∪ B).card = _
    rw [Finset.card_union_of_disjoint (dis r v), hA, hB]
  let ea : Fin d ≃ ↥A := Fintype.equivOfCardEq (by simpa using hA.symm)
  let eb : Fin t ≃ ↥B := Fintype.equivOfCardEq (by simpa using hB.symm)
  let I := Fin d ⊕ Fin t
  let p : I → V := Sum.elim (fun a => (ea a).val) (fun b => (eb b).val)
  have inj : Function.Injective p := by
    intro u w he
    rcases u with a | b <;> rcases w with c | f
    · exact congrArg Sum.inl (ea.injective (Subtype.ext he))
    · have h : (ea a).val = (eb f).val := he
      exact (Finset.disjoint_left.mp (dis r v) (ea a).property (h ▸ (eb f).property)).elim
    · have h : (eb b).val = (ea c).val := he
      exact (Finset.disjoint_left.mp (dis r v) (ea c).property (h ▸ (eb b).property)).elim
    · exact congrArg Sum.inr (eb.injective (Subtype.ext he))
  let e : I ↪ V := ⟨p, inj⟩
  have pk (u : I) : p u ∈ K := by
    rcases u with a | b
    · exact Finset.mem_union_left _ (ea a).property
    · exact Finset.mem_union_right _ (eb b).property
  have pre (z : V) (hz : z ∈ K) : ∃ u : I, p u = z := by
    rcases Finset.mem_union.mp hz with ha | hb
    · refine ⟨Sum.inl (ea.symm ⟨z, ha⟩), ?_⟩
      change (ea (ea.symm ⟨z, ha⟩)).val = z
      rw [Equiv.apply_symm_apply]
    · refine ⟨Sum.inr (eb.symm ⟨z, hb⟩), ?_⟩
      change (eb (eb.symm ⟨z, hb⟩)).val = z
      rw [Equiv.apply_symm_apply]
  have inK (a : Fin d) : F (p (Sum.inl a)) ⊆ K := by
    change F (ea a).val ⊆ F v ∪ secondNeighbors r v
    rw [← ball_eq]
    exact step (ea a).property
  have parent (b : Fin t) : ∃ a : Fin d, r (p (Sum.inl a)) (p (Sum.inr b)) := by
    have hb : (eb b).val ∈ secondNeighbors r v := (eb b).property
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    obtain ⟨u, hu, hub⟩ := hb.2.2
    have hua : u ∈ A := (memF v u).mpr hu
    refine ⟨ea.symm ⟨u, hua⟩, ?_⟩
    change r (ea (ea.symm ⟨u, hua⟩)).val (eb b).val
    simpa only [Equiv.apply_symm_apply] using hub
  let N (u : I) := Finset.univ.filter fun w : I => r (p u) (p w)
  have memN (u w : I) : w ∈ N u ↔ r (p u) (p w) := by simp [N]
  have row (a : Fin d) : (N (Sum.inl a)).map e = F (p (Sum.inl a)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz
      exact (memF ..).mpr ((memN ..).mp hu)
    · intro hz
      obtain ⟨u, rfl⟩ := pre z (inK a hz)
      exact Finset.mem_map.mpr ⟨u, (memN ..).mpr ((memF ..).mp hz), rfl⟩

  -- Record each exterior target once, by the set of second-layer vertices pointing to it.
  let pat (z : V) := Finset.univ.filter fun b : Fin t => r (p (Sum.inr b)) z
  let O := Finset.univ.filter fun z : V => z ∉ K ∧ (pat z).Nonempty
  let cnt (L : Finset (Fin t)) := (O.filter fun z => pat z = L).card
  have bound (L : Finset (Fin t)) : cnt L ≤ 2 * (d + t) := by
    by_cases h : L.Nonempty
    · obtain ⟨b, hb⟩ := h
      obtain ⟨a, ha⟩ := parent b
      have sub : O.filter (fun z => pat z = L) ⊆ F (p (Sum.inr b)) := by
        intro z hz
        have he := (Finset.mem_filter.mp hz).2
        have hzb : b ∈ pat z := he.symm ▸ hb
        exact (memF ..).mpr (Finset.mem_filter.mp hzb).2
      calc
        cnt L ≤ (F (p (Sum.inr b))).card := Finset.card_le_card sub
        _ ≤ (ball (F (p (Sum.inl a)))).card :=
          Finset.card_le_card (step ((memF ..).mpr ha))
        _ ≤ 2 * (F (p (Sum.inl a))).card := (small _).le
        _ ≤ _ := Nat.mul_le_mul_left 2 (by simpa only [hk] using Finset.card_le_card (inK a))
    · have sub : O.filter (fun z => pat z = L) ⊆ (∅ : Finset V) := by
        intro z hz
        obtain ⟨ho, he⟩ := Finset.mem_filter.mp hz
        have hh : (pat z).Nonempty := (Finset.mem_filter.mp ho).2.2
        exact (h (he ▸ hh)).elim
      have hh := Finset.card_le_card sub
      change (O.filter fun z => pat z = L).card ≤ _
      simp only [Finset.card_empty] at hh
      omega
  let m (L : Finset (Fin t)) : Fin (2 * (d + t) + 1) :=
    ⟨cnt L, Nat.lt_succ_of_le (bound L)⟩
  let hit (S : Finset I) (L : Finset (Fin t)) : Prop := ∃ b ∈ L, (Sum.inr b : I) ∈ S
  let C (S : Finset I) := S ∪ S.biUnion N
  have inside (S : Finset I) (w : I) : w ∈ C S ↔ p w ∈ ball (S.map e) := by
    simp only [C, ball, Finset.mem_union, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro (hw | ⟨u, hu, huw⟩)
      · exact Or.inl ⟨w, hw, rfl⟩
      · exact Or.inr ⟨p u, ⟨u, hu, rfl⟩, (memF ..).mpr ((memN ..).mp huw)⟩
    · rintro (⟨u, hu, he⟩ | ⟨z, ⟨u, hu, rfl⟩, hz⟩)
      · exact Or.inl (inj (show p u = p w from he) ▸ hu)
      · exact Or.inr ⟨u, hu, (memN ..).mpr ((memF ..).mp hz)⟩
  have outside (S : Finset I) {z : V} (hz : z ∉ K) :
      z ∈ ball (S.map e) ↔ hit S (pat z) := by
    constructor
    · intro hh
      rcases Finset.mem_union.mp hh with hm | hb
      · obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hm
        exact (hz (pk u)).elim
      · obtain ⟨w, hw, hwz⟩ := Finset.mem_biUnion.mp hb
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
        rcases u with a | b
        · exact (hz (inK a hwz)).elim
        · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (memF ..).mp hwz⟩, hu⟩
    · rintro ⟨b, hb, hs⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p (Sum.inr b), Finset.mem_map.mpr ⟨Sum.inr b, hs, rfl⟩,
          (memF ..).mpr (Finset.mem_filter.mp hb).2⟩)
  have ones (Q : V → Prop) [DecidablePred Q] :
      (O.filter Q).card = ∑ z ∈ O, if Q z then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter] <;> simp
  have total (S : Finset I) :
      (∑ L : Finset (Fin t), if hit S L then (m L).val else 0) =
        (ball (S.map e) \ K).card := calc
    _ = ∑ L : Finset (Fin t), ∑ z ∈ O,
          if pat z = L then (if hit S L then (1 : ℕ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro L _
      by_cases h : hit S L <;> simp [h, m, cnt, ones]
    _ = (O.filter (fun z => hit S (pat z))).card := by
      rw [Finset.sum_comm, ones]
      exact Finset.sum_congr rfl fun z _ => by simp
    _ = _ := by
      apply congrArg Finset.card
      ext z
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hz, _⟩, hh⟩
        exact ⟨(outside S hz).mpr hh, hz⟩
      · rintro ⟨hb, hz⟩
        have hh := (outside S hz).mp hb
        obtain ⟨b, hbl, _⟩ := hh
        exact ⟨⟨hz, b, hbl⟩, hh⟩
  let reach (S : Finset I) :=
    (C S).card + ∑ L : Finset (Fin t), if hit S L then (m L).val else 0
  have countBall (S : Finset I) : reach S = (ball (S.map e)).card := by
    let T := ball (S.map e)
    have he : (C S).map e = T ∩ K := by
      ext z
      constructor
      · intro hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
        exact Finset.mem_inter.mpr ⟨(inside S w).mp hw, pk w⟩
      · intro hz
        obtain ⟨ht', hk'⟩ := Finset.mem_inter.mp hz
        obtain ⟨w, rfl⟩ := pre z hk'
        exact Finset.mem_map.mpr ⟨w, (inside S w).mpr ht', rfl⟩
    have splitT : T ∩ K ∪ (T \ K) = T := by
      ext z
      by_cases h : z ∈ K <;> simp [h]
    have disT : Disjoint (T ∩ K) (T \ K) := Finset.disjoint_left.mpr fun _ h h' =>
      (Finset.mem_sdiff.mp h').2 (Finset.mem_inter.mp h).2
    change (C S).card + _ = T.card
    rw [total, ← Finset.card_map (f := e) (s := C S), he]
    exact (Finset.card_union_of_disjoint disT).symm.trans (congrArg Finset.card splitT)

  refine ⟨N, m, fun i j h h' => hr.asymmetric ((memN ..).mp h) ((memN ..).mp h'), ?_, ?_, ?_⟩
  · intro b
    obtain ⟨a, ha⟩ := parent b
    exact ⟨a, (memN ..).mpr ha⟩
  · intro j
    change d < reach {j}
    rw [countBall]
    have hn : p j ∉ F (p j) := fun h => hr.loopless _ ((memF ..).mp h)
    have he : (ball (({j} : Finset I).map e)).card = (F (p j)).card + 1 := by
      change (ball (({j} : Finset I).map e)).card = _
      simp [ball, e, hn]
    rw [he]
    exact Nat.lt_succ_of_le (hmin _)
  · intro a
    let U := N (Sum.inl a)
    have hu : U.map e = F (p (Sum.inl a)) := row a
    have hc : U.card = (F (p (Sum.inl a))).card := by
      simpa only [Finset.card_map] using congrArg Finset.card hu
    change reach U < 2 * U.card ∧ ∀ S ⊂ U, 2 * S.card ≤ reach S
    constructor
    · rw [countBall, hu, hc]
      exact small _
    · intro S hS
      have hlt : S < U := hS
      have hm : S.map e ⊂ F (p (Sum.inl a)) := by
        rw [← hu]
        apply lt_of_le_of_ne
        · intro z hz
          obtain ⟨u, h, rfl⟩ := Finset.mem_map.mp hz
          exact Finset.mem_map.mpr ⟨u, hlt.le h, rfl⟩
        · intro he
          exact (Finset.card_lt_card hS).ne (by
            simpa only [Finset.card_map] using congrArg Finset.card he)
      rw [countBall]
      simpa only [Finset.card_map] using prune _ _ hm
```
