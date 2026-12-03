import Mathlib

namespace Problem

structure IsOriented {V : Type} (r : V → V → Prop) : Prop where
  loopless : ∀ v, ¬ r v v
  asymmetric : ∀ {u v}, r u v → ¬ r v u

noncomputable def firstNeighbors {V : Type} [Fintype V] (r : V → V → Prop) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (r v)

noncomputable def secondNeighbors {V : Type} [Fintype V] (r : V → V → Prop) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun w =>
    w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w)

def P : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop), IsOriented r →
    ∃ v, (firstNeighbors r v).card ≤ (secondNeighbors r v).card


namespace VertexDeletion

attribute [local instance] Classical.propDecidable

abbrev Rest {V : Type} (x : V) := {u : V // u ≠ x}

abbrev restrict {V : Type} (r : V → V → Prop) (x : V)
    (u w : Rest x) : Prop := r u.val w.val

def incl {V : Type} (x : V) : Rest x ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

theorem mem_first {V : Type} [Fintype V] {r : V → V → Prop} {v w : V} :
    w ∈ firstNeighbors r v ↔ r v w := by
  simp [firstNeighbors]

theorem mem_second {V : Type} [Fintype V] {r : V → V → Prop} {v w : V} :
    w ∈ secondNeighbors r v ↔ w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w := by
  simp [secondNeighbors]

theorem map_first {V : Type} [Fintype V] (r : V → V → Prop) (x : V) (v : Rest x) :
    (firstNeighbors (restrict r x) v).map (incl x) = (firstNeighbors r v.val).erase x := by
  ext w
  constructor
  · intro hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
    exact Finset.mem_erase.mpr ⟨u.property, mem_first.mpr (mem_first.mp hu)⟩
  · intro hw
    obtain ⟨hne, hu⟩ := Finset.mem_erase.mp hw
    exact Finset.mem_map.mpr ⟨⟨w, hne⟩, mem_first.mpr (mem_first.mp hu), rfl⟩

theorem map_second_subset {V : Type} [Fintype V] (r : V → V → Prop) (x : V)
    (v : Rest x) :
    (secondNeighbors (restrict r x) v).map (incl x) ⊆ secondNeighbors r v.val := by
  intro w hw
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
  obtain ⟨hne, hn, z, hvz, hzu⟩ := mem_second.mp hu
  exact mem_second.mpr ⟨fun e => hne (Subtype.ext e), hn, z.val, hvz, hzu⟩

structure Marked {V : Type} [Fintype V] (r : V → V → Prop) (v x : V) : Prop where
  edge : r v x
  tight : (firstNeighbors r v).card = (secondNeighbors r v).card + 1
  keeps : ∀ w ∈ secondNeighbors r v, ∃ u, u ≠ x ∧ r v u ∧ r u w

theorem deletion_rigidity {V : Type} [Fintype V] (r : V → V → Prop) (x : V)
    (v : Rest x) (hb : (secondNeighbors r v.val).card < (firstNeighbors r v.val).card)
    (hg : (firstNeighbors (restrict r x) v).card ≤ (secondNeighbors (restrict r x) v).card) :
    Marked r v.val x ∧
      (secondNeighbors (restrict r x) v).map (incl x) = secondNeighbors r v.val := by
  have hf := congrArg Finset.card (map_first r x v)
  rw [Finset.card_map] at hf
  have hsub := map_second_subset r x v
  have hs := Finset.card_le_card hsub
  rw [Finset.card_map] at hs
  have hx : x ∈ firstNeighbors r v.val := by
    by_contra hn
    have he : (firstNeighbors (restrict r x) v).card = (firstNeighbors r v.val).card := by
      simpa [hn] using hf
    omega
  have hsucc := Finset.card_erase_add_one hx
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_map]; omega)
  refine ⟨⟨mem_first.mp hx, by omega, ?_⟩, heq⟩
  intro w hw
  rw [← heq] at hw
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
  obtain ⟨_, _, z, hvz, hzu⟩ := mem_second.mp hu
  exact ⟨z.val, z.property, hvz, hzu⟩

theorem marked_incoming {V : Type} [Fintype V] (r : V → V → Prop) (hr : IsOriented r)
    (hbad : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card)
    (hmin : ∀ (W : Type) [Fintype W] [Nonempty W], Fintype.card W < Fintype.card V →
      ∀ s : W → W → Prop, IsOriented s →
        ∃ w, (firstNeighbors s w).card ≤ (secondNeighbors s w).card)
    (x : V) : ∃ v, Marked r v x := by
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hbad x))
  have hne : y ≠ x := by
    rintro rfl
    exact hr.loopless x (mem_first.mp hy)
  letI : Nonempty (Rest x) := ⟨⟨y, hne⟩⟩
  have hlt : Fintype.card (Rest x) < Fintype.card V := by
    calc
      Fintype.card (Rest x) = ((Finset.univ : Finset (Rest x)).map (incl x)).card := by simp
      _ < (Finset.univ : Finset V).card := by
        apply Finset.card_lt_card
        apply lt_of_le_of_ne (Finset.subset_univ _)
        intro e
        have hx : x ∈ (Finset.univ : Finset (Rest x)).map (incl x) := e.symm ▸ Finset.mem_univ x
        obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hx
        exact u.property hu
      _ = Fintype.card V := rfl
  have ho : IsOriented (restrict r x) :=
    ⟨fun u => hr.loopless u.val, fun {_ _} h => hr.asymmetric h⟩
  obtain ⟨v, hg⟩ := hmin (Rest x) hlt (restrict r x) ho
  exact ⟨v.val, (deletion_rigidity r x v (hbad v.val) hg).1⟩

end VertexDeletion



end Problem
