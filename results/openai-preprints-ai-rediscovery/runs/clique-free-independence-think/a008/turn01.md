```lean
/-- Fix a maximum independent set `I` and a book with spine `uv`. Its
unoccupied pages admit a fixed set `M` of distinct blocker witnesses, none
shared by `u` and `v`. Simultaneously for every deletion `T`, the number of
pages freed is at most the number of witnesses deleted. -/
theorem book_thinning_distinct_blockers
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h4 : G.CliqueFree 4) {u v : V} (huv : G.Adj u v)
    (I : Finset V) (hi : G.IsIndepSet (I : Set V))
    (hm : ∀ J : Finset V, G.IsIndepSet (J : Set V) → J.card ≤ I.card) :
    let A := (Finset.univ.filter (fun x : V => G.Adj u x ∧ G.Adj v x)) \ I
    let B := fun x : V => I.filter (G.Adj x)
    ∃ M ⊆ I \ (B u ∩ B v), M.card = A.card ∧
      ∀ T : Finset V,
        (A.filter (fun x => B x ⊆ T)).card ≤ (M ∩ T).card := by
  let A := (Finset.univ.filter (fun x : V => G.Adj u x ∧ G.Adj v x)) \ I
  let B := fun x : V => I.filter (G.Adj x)
  change ∃ M ⊆ I \ (B u ∩ B v), M.card = A.card ∧
    ∀ T : Finset V, (A.filter (fun x => B x ⊆ T)).card ≤ (M ∩ T).card
  classical
  have pages_indep {a b : V}
      (ha : G.Adj u a ∧ G.Adj v a) (hb : G.Adj u b ∧ G.Adj v b) :
      ¬ G.Adj a b := by
    obtain ⟨hua, hva⟩ := ha
    obtain ⟨hub, hvb⟩ := hb
    intro hab
    apply h4 ({u, v, a, b} : Finset V)
    constructor
    · intro x hx y hy hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx | hx | hx <;>
        rcases hy with hy | hy | hy | hy <;> subst x <;> subst y <;>
        first | exact (hne rfl).elim | assumption | exact G.symm (by assumption)
    · simp [huv.ne, hua.ne, hub.ne, hva.ne, hvb.ne, hab.ne]
  have page {x : V} (hx : x ∈ A) : G.Adj u x ∧ G.Adj v x :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
  let inc : ↥A ↪ V := ⟨fun a => a.val, fun _ _ h => Subtype.ext h⟩
  let N := fun a : ↥A => B a.val
  have hall (S : Finset ↥A) : S.card ≤ (S.biUnion N).card := by
    let W := S.map inc
    let D := S.biUnion N
    have hW {x : V} (hx : x ∈ W) : x ∈ A := by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
      exact a.property
    have hD : D ⊆ I := by
      intro z hz
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hz
      exact (Finset.mem_filter.mp ha).1
    have hd : Disjoint W (I \ D) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (Finset.mem_sdiff.mp (hW hx)).2 (Finset.mem_sdiff.mp hy).1
    have cross {x y : V} (hx : x ∈ W) (hy : y ∈ I \ D) : ¬ G.Adj x y := by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      intro hadj
      apply (Finset.mem_sdiff.mp hy).2
      exact Finset.mem_biUnion.mpr
        ⟨a, ha, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, hadj⟩⟩
    have hnew : G.IsIndepSet ((W ∪ (I \ D) : Finset V) : Set V) := by
      intro x hx y hy hne
      rcases Finset.mem_union.mp hx with hx | hx <;>
        rcases Finset.mem_union.mp hy with hy | hy
      · exact pages_indep (page (hW hx)) (page (hW hy))
      · exact cross hx hy
      · exact fun h => cross hy hx h.symm
      · exact hi (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hne
    have hc := hm _ hnew
    rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hD] at hc
    have hw : W.card = S.card := by simp [W]
    have hle := Finset.card_le_card hD
    change S.card ≤ D.card
    omega
  obtain ⟨f, hf, hfN⟩ :
      ∃ f : ↥A → V, Function.Injective f ∧ ∀ a, f a ∈ N a := by
    first
    | exact (Finset.all_card_le_biUnion_card_iff_existsInjective N).mp hall
    | exact Finset.all_card_le_biUnion_card_iff_existsInjective.mp hall
    | exact?
  let e : ↥A ↪ V := ⟨f, hf⟩
  let M := (Finset.univ : Finset ↥A).map e
  have witness (a : ↥A) : f a ∈ I ∧ G.Adj a.val (f a) :=
    Finset.mem_filter.mp (hfN a)
  refine ⟨M, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hz
    refine Finset.mem_sdiff.mpr ⟨(witness a).1, ?_⟩
    intro h
    obtain ⟨hu, hv⟩ := Finset.mem_inter.mp h
    exact pages_indep (page a.property)
      ⟨(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩ (witness a).2
  · simp [M]
  · intro T
    let S := (Finset.univ : Finset ↥A).filter (fun a => B a.val ⊆ T)
    have hS : S.map inc = A.filter (fun x => B x ⊆ T) := by
      ext x
      constructor
      · intro hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_filter.mpr ⟨a.property, (Finset.mem_filter.mp ha).2⟩
      · intro hx
        obtain ⟨ha, ht⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_map.mpr
          ⟨⟨x, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
    have he : S.map e ⊆ M ∩ T := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩,
          (Finset.mem_filter.mp ha).2 (hfN a)⟩
    rw [← hS, Finset.card_map]
    simpa only [Finset.card_map] using Finset.card_le_card he
```
