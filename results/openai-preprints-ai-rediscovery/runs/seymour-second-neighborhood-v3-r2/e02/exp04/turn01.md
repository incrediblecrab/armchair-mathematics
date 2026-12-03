```lean
namespace VertexDeletion

def MinimalBad {V : Type} [Fintype V] (r : V → V → Prop) : Prop :=
  (∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card) ∧
  ∀ (W : Type) [Fintype W] [Nonempty W], Fintype.card W < Fintype.card V →
    ∀ (s : W → W → Prop), IsOriented s →
      ∃ w, (firstNeighbors s w).card ≤ (secondNeighbors s w).card

theorem minimalBad_of_notP (h : ¬ P) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (r : V → V → Prop),
      IsOriented r ∧ MinimalBad r := by
  classical
  let B (n : ℕ) : Prop :=
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (r : V → V → Prop),
      Fintype.card V = n ∧ IsOriented r ∧
        ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card
  have hex : ∃ n, B n := by
    by_contra hn
    apply h
    intro V _ _ r hr
    by_contra! hbad
    exact hn ⟨_, V, inferInstance, inferInstance, r, rfl, hr, hbad⟩
  obtain ⟨V, fV, nV, r, hc, hr, hb⟩ := Nat.find_spec hex
  refine ⟨V, fV, nV, r, hr, hb, ?_⟩
  intro W _ _ hlt s hs
  by_contra! hall
  exact Nat.find_min hex (hc ▸ hlt) ⟨W, inferInstance, inferInstance, s, rfl, hs, hall⟩

noncomputable def lostVia {V : Type} [Fintype V] (r : V → V → Prop)
    (v : V) (Q : Finset V) : Finset V := by
  classical
  exact (secondNeighbors r v).filter (fun w => ∀ u, r v u → r u w → u ∈ Q)

theorem mem_lostVia {V : Type} [Fintype V] (r : V → V → Prop) (v w : V)
    (Q : Finset V) :
    w ∈ lostVia r v Q ↔ w ∈ secondNeighbors r v ∧ ∀ u, r v u → r u w → u ∈ Q := by
  classical
  simp only [lostVia, Finset.mem_filter]

abbrev Kept {V : Type} (D : Finset V) := {x : V // x ∉ D}

abbrev induced {V : Type} (r : V → V → Prop) (D : Finset V) (a b : Kept D) : Prop :=
  r a.val b.val

theorem cards_after {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Prop)
    (D : Finset V) (v : Kept D) :
    (firstNeighbors (induced r D) v).card = (firstNeighbors r v.val \ D).card ∧
    (secondNeighbors (induced r D) v).card =
      (secondNeighbors r v.val \ (D ∪ lostVia r v.val (firstNeighbors r v.val ∩ D))).card := by
  let e : Kept D ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have nf {X : Type} [Fintype X] (s : X → X → Prop) (a b : X) :
      b ∈ firstNeighbors s a ↔ s a b := by classical simp [firstNeighbors]
  have h₁ : (firstNeighbors (induced r D) v).map e = firstNeighbors r v.val \ D := by
    ext w
    constructor
    · intro hw
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hw
      exact Finset.mem_sdiff.mpr ⟨(nf r _ _).mpr ((nf _ _ _).mp hb), b.property⟩
    · intro hw
      obtain ⟨hb, hd⟩ := Finset.mem_sdiff.mp hw
      exact Finset.mem_map.mpr ⟨⟨w, hd⟩, (nf _ _ _).mpr ((nf r _ _).mp hb), rfl⟩
  have h₂ : (secondNeighbors (induced r D) v).map e =
      secondNeighbors r v.val \ (D ∪ lostVia r v.val (firstNeighbors r v.val ∩ D)) := by
    ext w
    constructor
    · intro hw
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hw
      obtain ⟨hne, hn, u, hu, hub⟩ := (template_mem_secondNeighbors _ _ _).mp hb
      refine Finset.mem_sdiff.mpr ⟨(template_mem_secondNeighbors r _ _).mpr
        ⟨fun he => hne (Subtype.ext he), hn, u.val, hu, hub⟩, ?_⟩
      intro hx
      rcases Finset.mem_union.mp hx with hd | hl
      · exact b.property hd
      · exact u.property (Finset.mem_inter.mp
          (((mem_lostVia _ _ _ _).mp hl).2 u.val hu hub)).2
    · intro hw
      obtain ⟨ht, hnot⟩ := Finset.mem_sdiff.mp hw
      have hd : w ∉ D := fun h => hnot (Finset.mem_union.mpr (Or.inl h))
      obtain ⟨hne, hn, _⟩ := (template_mem_secondNeighbors r _ _).mp ht
      have hpath : ∃ u, r v.val u ∧ r u w ∧ u ∉ D := by
        by_contra hnone
        apply hnot
        apply Finset.mem_union.mpr
        right
        apply (mem_lostVia _ _ _ _).mpr
        refine ⟨ht, fun u hu huw => Finset.mem_inter.mpr ⟨(nf r _ _).mpr hu, ?_⟩⟩
        by_contra huD
        exact hnone ⟨u, hu, huw, huD⟩
      obtain ⟨u, hu, huw, huD⟩ := hpath
      refine Finset.mem_map.mpr ⟨⟨w, hd⟩, (template_mem_secondNeighbors _ _ _).mpr ?_, rfl⟩
      exact ⟨fun he => hne (congrArg Subtype.val he), hn, ⟨u, huD⟩, hu, huw⟩
  exact ⟨by simpa only [Finset.card_map] using congrArg Finset.card h₁,
    by simpa only [Finset.card_map] using congrArg Finset.card h₂⟩

theorem deletion_witness {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Prop)
    (hr : IsOriented r) (hm : MinimalBad r) (D : Finset V)
    (hD : D.Nonempty) (hkeep : ∃ x, x ∉ D) :
    ∃ v ∉ D, (firstNeighbors r v \ D).card ≤
      (secondNeighbors r v \ (D ∪ lostVia r v (firstNeighbors r v ∩ D))).card := by
  obtain ⟨x, hx⟩ := hkeep
  letI : Nonempty (Kept D) := ⟨⟨x, hx⟩⟩
  let e : Kept D ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hlt : Fintype.card (Kept D) < Fintype.card V := by
    by_contra! h
    have heq : Finset.univ.map e = (Finset.univ : Finset V) :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using h)
    obtain ⟨z, hz⟩ := hD
    have hz' : z ∈ Finset.univ.map e := heq ▸ Finset.mem_univ z
    obtain ⟨b, _, heb⟩ := Finset.mem_map.mp hz'
    rw [← heb] at hz
    exact b.property hz
  have hs : IsOriented (induced r D) :=
    ⟨fun a => hr.loopless a.val, fun {_ _} h => hr.asymmetric h⟩
  obtain ⟨v, hv⟩ := hm.2 (Kept D) hlt (induced r D) hs
  obtain ⟨h₁, h₂⟩ := cards_after r D v
  exact ⟨v.val, v.property, by rwa [h₁, h₂] at hv⟩

end VertexDeletion
```
