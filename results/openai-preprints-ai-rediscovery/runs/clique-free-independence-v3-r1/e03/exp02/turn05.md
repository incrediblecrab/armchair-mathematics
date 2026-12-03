```lean
noncomputable def faceExtensions {V : Type} (G : SimpleGraph V)
    (U F : Finset V) : Finset V := by
  classical
  exact U.filter fun x => ∀ a ∈ F, G.Adj a x

theorem mem_faceExtensions {V : Type} {G : SimpleGraph V} {U F : Finset V} {x : V} :
    x ∈ faceExtensions G U F ↔ x ∈ U ∧ ∀ a ∈ F, G.Adj a x := by
  classical
  simp [faceExtensions]

noncomputable def linkCliques {V : Type} (G : SimpleGraph V) (U : Finset V)
    (v : V) (k : ℕ) : Finset (Finset V) := by
  classical
  exact ((faceExtensions G U {v}).powersetCard k).filter fun (S : Finset V) =>
    G.IsClique (S : Set V)

theorem mem_linkCliques {V : Type} {G : SimpleGraph V} {U S : Finset V} {v : V} {k : ℕ} :
    S ∈ linkCliques G U v k ↔ S ⊆ faceExtensions G U {v} ∧ S.card = k ∧
      G.IsClique (S : Set V) := by
  classical
  simp only [linkCliques, Finset.mem_filter, Finset.mem_powersetCard]
  tauto

theorem linkCliques_card_le {V : Type} (G : SimpleGraph V) (U : Finset V)
    (v : V) (k : ℕ) :
    (linkCliques G U v k).card ≤ (faceExtensions G U {v}).card.choose k := by
  classical
  unfold linkCliques
  exact (Finset.card_filter_le ..).trans_eq (Finset.card_powersetCard ..)

theorem link_extension_count {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (v : V) (k : ℕ) :
    (linkCliques G U v (k+1)).card * (k+1) =
      ∑ S ∈ linkCliques G U v k, (faceExtensions G U (insert v S)).card := by
  classical
  have erase_mem (S : Finset V) (hS : S ∈ linkCliques G U v (k+1))
      (x : V) (hx : x ∈ S) :
      S.erase x ∈ linkCliques G U v k ∧ x ∈ faceExtensions G U (insert v (S.erase x)) := by
    obtain ⟨hN, hc, hcl⟩ := mem_linkCliques.mp hS
    have hs := Finset.erase_subset x S
    constructor
    · refine mem_linkCliques.mpr ⟨hs.trans hN, ?_, ?_⟩
      · simp [Finset.card_erase_of_mem hx, hc]
      · exact fun _ ha _ hb hab => hcl (hs ha) (hs hb) hab
    · obtain ⟨hu, hv⟩ := mem_faceExtensions.mp (hN hx)
      refine mem_faceExtensions.mpr ⟨hu, ?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hv _ (Finset.mem_singleton_self _)
      · exact hcl (hs ha) hx (Finset.mem_erase.mp ha).1
  have insert_mem (S : Finset V) (hS : S ∈ linkCliques G U v k)
      (x : V) (hx : x ∈ faceExtensions G U (insert v S)) :
      insert x S ∈ linkCliques G U v (k+1) ∧ x ∉ S := by
    obtain ⟨hN, hc, hcl⟩ := mem_linkCliques.mp hS
    obtain ⟨hu, ha⟩ := mem_faceExtensions.mp hx
    have hxS : x ∉ S := fun h => (ha x (Finset.mem_insert_of_mem h)).ne rfl
    refine ⟨mem_linkCliques.mpr ⟨?_, ?_, ?_⟩, hxS⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact mem_faceExtensions.mpr ⟨hu, fun a hav =>
          ha a (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hav)))⟩
      · exact hN hb
    · simp [hxS, hc]
    · rw [Finset.coe_insert]
      exact SimpleGraph.isClique_insert.mpr
        ⟨hcl, fun b hb _ => (ha b (Finset.mem_insert_of_mem hb)).symm⟩
  let A : Finset (Σ _ : Finset V, V) := (linkCliques G U v (k+1)).sigma fun S => S
  let B : Finset (Σ _ : Finset V, V) :=
    (linkCliques G U v k).sigma fun S => faceExtensions G U (insert v S)
  have hAB : A.card = B.card := by
    apply Finset.card_bij' (fun a _ => ⟨a.1.erase a.2, a.2⟩)
      (fun b _ => ⟨insert b.2 b.1, b.2⟩)
    · intro a ha
      obtain ⟨hs, hx⟩ := Finset.mem_sigma.mp ha
      exact Finset.mem_sigma.mpr (erase_mem _ hs _ hx)
    · intro b hb
      obtain ⟨hs, hx⟩ := Finset.mem_sigma.mp hb
      exact Finset.mem_sigma.mpr ⟨(insert_mem _ hs _ hx).1, Finset.mem_insert_self ..⟩
    · rintro ⟨S, x⟩ ha
      change (⟨insert x (S.erase x), x⟩ : Σ _ : Finset V, V) = ⟨S,x⟩
      rw [Finset.insert_erase (Finset.mem_sigma.mp ha).2]
    · rintro ⟨S, x⟩ hb
      change (⟨(insert x S).erase x, x⟩ : Σ _ : Finset V, V) = ⟨S,x⟩
      obtain ⟨hs, hx⟩ := Finset.mem_sigma.mp hb
      rw [Finset.erase_insert (insert_mem S hs x hx).2]
  have hsum : ∑ S ∈ linkCliques G U v (k+1), S.card =
      (linkCliques G U v (k+1)).card * (k+1) :=
    Finset.sum_const_nat fun S hS => (mem_linkCliques.mp hS).2.1
  simpa only [A, B, Finset.card_sigma, hsum] using hAB
```
