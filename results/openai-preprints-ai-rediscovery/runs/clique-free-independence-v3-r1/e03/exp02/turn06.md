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
    refine Finset.card_bij' (s := A) (t := B)
      (fun a _ => ⟨a.1.erase a.2, a.2⟩) (fun b _ => ⟨insert b.2 b.1, b.2⟩)
      ?_ ?_ ?_ ?_
    · rintro ⟨S, x⟩ ha
      obtain ⟨hs, hx⟩ := Finset.mem_sigma.mp ha
      change (⟨S.erase x, x⟩ : Σ _ : Finset V, V) ∈
        (linkCliques G U v k).sigma (fun T => faceExtensions G U (insert v T))
      rw [Finset.mem_sigma]
      exact erase_mem S hs x hx
    · rintro ⟨S, x⟩ hb
      obtain ⟨hs, hx⟩ := Finset.mem_sigma.mp hb
      change (⟨insert x S, x⟩ : Σ _ : Finset V, V) ∈
        (linkCliques G U v (k+1)).sigma (fun T => T)
      rw [Finset.mem_sigma]
      exact ⟨(insert_mem S hs x hx).1, Finset.mem_insert_self x S⟩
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

theorem exists_large_rooted_face {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (v : V) (k b : ℕ)
    (h : (faceExtensions G U {v}).card.choose k * b <
      (linkCliques G U v (k+1)).card * (k+1)) :
    ∃ S ∈ linkCliques G U v k, b < (faceExtensions G U (insert v S)).card := by
  classical
  by_contra! hsmall
  rw [link_extension_count] at h
  have hsum := Finset.sum_le_card_nsmul (linkCliques G U v k)
    (fun S => (faceExtensions G U (insert v S)).card) b hsmall
  rw [nsmul_eq_mul] at hsum
  exact (not_lt_of_ge (hsum.trans
    (Nat.mul_le_mul_right b (linkCliques_card_le G U v k)))) h
```
