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


namespace CycleSetDeletion

attribute [local instance] Classical.propDecidable

abbrev Outside {V : Type} (S : Finset V) := {u : V // u ∉ S}

abbrev induced {V : Type} (r : V → V → Prop) (S : Finset V)
    (v w : Outside S) := r v.val w.val

def incl {V : Type} (S : Finset V) : Outside S ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

private theorem mem_first {V : Type} [Fintype V] {r : V → V → Prop} {v w : V} :
    w ∈ firstNeighbors r v ↔ r v w := by
  simp [firstNeighbors]

private theorem mem_second {V : Type} [Fintype V] {r : V → V → Prop} {v w : V} :
    w ∈ secondNeighbors r v ↔ w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w := by
  simp [secondNeighbors]

theorem first_image {V : Type} [Fintype V] (r : V → V → Prop) (S : Finset V)
    (v : Outside S) :
    (firstNeighbors (induced r S) v).map (incl S) = firstNeighbors r v.val \ S := by
  ext w
  constructor
  · intro hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
    have he := (mem_first (r := induced r S) (v := v) (w := u)).mp hu
    exact Finset.mem_sdiff.mpr ⟨mem_first.mpr he, u.property⟩
  · intro hw
    obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp hw
    have he := (mem_first (r := r) (v := v.val) (w := w)).mp hu
    exact Finset.mem_map.mpr ⟨⟨w, hn⟩, mem_first.mpr he, rfl⟩

theorem second_image {V : Type} [Fintype V] (r : V → V → Prop) (S : Finset V)
    (v : Outside S) :
    (secondNeighbors (induced r S) v).map (incl S) ⊆ secondNeighbors r v.val \ S := by
  intro w hw
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
  obtain ⟨hne, hn, z, hvz, hzu⟩ := mem_second.mp hu
  exact Finset.mem_sdiff.mpr
    ⟨mem_second.mpr ⟨fun e => hne (Subtype.ext e), hn, z.val, hvz, hzu⟩, u.property⟩

noncomputable def hidden {V : Type} [Fintype V] (r : V → V → Prop) (S : Finset V)
    (v : Outside S) : Finset V :=
  (secondNeighbors r v.val \ S) \ (secondNeighbors (induced r S) v).map (incl S)

private theorem split_card {V : Type} (s t : Finset V) :
    (s \ t).card + (s ∩ t).card = s.card := by
  classical
  have hd : Disjoint (s \ t) (s ∩ t) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp hb).2
  have he : (s \ t) ∪ (s ∩ t) = s := by
    ext a
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [← Finset.card_union_of_disjoint hd, he]

private theorem remove_card {V : Type} (s t : Finset V) (ht : t ⊆ s) :
    (s \ t).card + t.card = s.card := by
  have he : s ∩ t = t := by
    ext a
    simp only [Finset.mem_inter]
    exact ⟨And.right, fun h => ⟨ht h, h⟩⟩
  simpa only [he] using split_card s t

theorem deletion_balance {V : Type} [Fintype V] (r : V → V → Prop) (S : Finset V)
    (v : Outside S) :
    (firstNeighbors (induced r S) v).card ≤ (secondNeighbors (induced r S) v).card ↔
      (firstNeighbors r v.val).card + (secondNeighbors r v.val ∩ S).card +
        (hidden r S v).card ≤ (secondNeighbors r v.val).card +
          (firstNeighbors r v.val ∩ S).card := by
  have hf := split_card (firstNeighbors r v.val) S
  rw [← first_image r S v, Finset.card_map] at hf
  have hs := split_card (secondNeighbors r v.val) S
  have hl := remove_card _ _ (second_image r S v)
  change (hidden r S v).card + ((secondNeighbors (induced r S) v).map (incl S)).card =
    (secondNeighbors r v.val \ S).card at hl
  rw [Finset.card_map] at hl
  constructor <;> intro h <;> omega

noncomputable def internalTails {V : Type} [Fintype V] (r : V → V → Prop)
    (S : Finset V) (σ : V ↪ V) (v : V) : Finset V :=
  (firstNeighbors r v ∩ S).filter (fun a => r v (σ a))

theorem cycle_cover_bound {V : Type} [Fintype V] (r : V → V → Prop) (S : Finset V)
    (σ : V ↪ V) (hstep : ∀ a ∈ S, σ a ∈ S ∧ r a (σ a)) (v : Outside S)
    (hg : (firstNeighbors (induced r S) v).card ≤ (secondNeighbors (induced r S) v).card) :
    (firstNeighbors r v.val).card + (hidden r S v).card ≤
      (secondNeighbors r v.val).card + (internalTails r S σ v.val).card := by
  classical
  let A := firstNeighbors r v.val ∩ S
  let T := internalTails r S σ v.val
  have hTA : T ⊆ A := by
    intro a ha
    change a ∈ A.filter (fun b => r v.val (σ b)) at ha
    exact (Finset.mem_filter.mp ha).1
  have hsub : (A \ T).map σ ⊆ secondNeighbors r v.val ∩ S := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨haA, haT⟩ := Finset.mem_sdiff.mp ha
    have ha' : a ∈ firstNeighbors r v.val ∧ a ∈ S := Finset.mem_inter.mp haA
    obtain ⟨hσS, haσ⟩ := hstep a ha'.2
    have hnot : ¬ r v.val (σ a) := by
      intro he
      apply haT
      change a ∈ A.filter (fun b => r v.val (σ b))
      exact Finset.mem_filter.mpr ⟨haA, he⟩
    have hne : σ a ≠ v.val := fun e => v.property (e ▸ hσS)
    exact Finset.mem_inter.mpr
      ⟨mem_second.mpr ⟨hne, hnot, a, mem_first.mp ha'.1, haσ⟩, hσS⟩
  have hs := Finset.card_le_card hsub
  rw [Finset.card_map] at hs
  have hp := remove_card A T hTA
  have hb := (deletion_balance r S v).mp hg
  change _ ≤ (secondNeighbors r v.val).card + A.card at hb
  change _ ≤ (secondNeighbors r v.val).card + T.card
  omega

theorem minimal_cycle_cover_attachment {V : Type} [Fintype V] (r : V → V → Prop)
    (hr : IsOriented r)
    (hbad : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card)
    (hmin : ∀ (W : Type) [Fintype W] [Nonempty W], Fintype.card W < Fintype.card V →
      ∀ s : W → W → Prop, IsOriented s →
        ∃ w, (firstNeighbors s w).card ≤ (secondNeighbors s w).card)
    (S : Finset V) [Nonempty (Outside S)] (hS : S.Nonempty)
    (σ : V ↪ V) (hstep : ∀ a ∈ S, σ a ∈ S ∧ r a (σ a)) :
    ∃ v : Outside S,
      (firstNeighbors r v.val).card + (hidden r S v).card ≤
        (secondNeighbors r v.val).card + (internalTails r S σ v.val).card ∧
      ∃ a ∈ S, r v.val a ∧ r v.val (σ a) := by
  classical
  obtain ⟨x, hx⟩ := hS
  have hlt : Fintype.card (Outside S) < Fintype.card V := by
    calc
      Fintype.card (Outside S) = ((Finset.univ : Finset (Outside S)).map (incl S)).card := by simp
      _ < (Finset.univ : Finset V).card := by
        apply Finset.card_lt_card
        apply lt_of_le_of_ne (Finset.subset_univ _)
        intro e
        have hx' : x ∈ (Finset.univ : Finset (Outside S)).map (incl S) := e.symm ▸ Finset.mem_univ x
        obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hx'
        apply u.property
        change (incl S) u ∈ S
        rw [hu]
        exact hx
      _ = Fintype.card V := rfl
  have ho : IsOriented (induced r S) :=
    ⟨fun u => hr.loopless u.val, fun {_ _} h => hr.asymmetric h⟩
  obtain ⟨v, hg⟩ := hmin (Outside S) hlt (induced r S) ho
  have hb := cycle_cover_bound r S σ hstep v hg
  have hv := hbad v.val
  have hp : 0 < (internalTails r S σ v.val).card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hp
  change a ∈ (firstNeighbors r v.val ∩ S).filter (fun z => r v.val (σ z)) at ha
  obtain ⟨ha', hσ⟩ := Finset.mem_filter.mp ha
  obtain ⟨he, haS⟩ := Finset.mem_inter.mp ha'
  exact ⟨v, hb, a, haS, mem_first.mp he, hσ⟩

end CycleSetDeletion



end Problem
