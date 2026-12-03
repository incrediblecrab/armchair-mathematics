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


open scoped Classical

def restrictOff {V : Type} (r : V → V → Prop) (S : Finset V) :
    {x : V // x ∉ S} → {x : V // x ∉ S} → Prop :=
  fun x y => r x.val y.val

def offEmbedding {V : Type} (S : Finset V) : {x : V // x ∉ S} ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

noncomputable def lostVia {V : Type} [Fintype V] (r : V → V → Prop)
    (v : V) (S : Finset V) : Finset V := by
  classical
  exact (secondNeighbors r v \ S).filter (fun w => ∀ u, r v u → r u w → u ∈ S)

theorem memSecond_iff {V : Type} [Fintype V] (r : V → V → Prop) (v w : V) :
    w ∈ secondNeighbors r v ↔ w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w := by
  classical
  simp [secondNeighbors]

theorem first_map_off {V : Type} [Fintype V] (r : V → V → Prop)
    (S : Finset V) (v : {x : V // x ∉ S}) :
    (firstNeighbors (restrictOff r S) v).map (offEmbedding S) =
      firstNeighbors r v.val \ S := by
  classical
  ext w
  simp only [Finset.mem_map, Finset.mem_sdiff, firstNeighbors,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, h, rfl⟩
    exact ⟨h, u.property⟩
  · rintro ⟨h, hw⟩
    exact ⟨⟨w, hw⟩, h, rfl⟩

theorem second_map_off {V : Type} [Fintype V] (r : V → V → Prop)
    (S : Finset V) (v : {x : V // x ∉ S}) :
    (secondNeighbors (restrictOff r S) v).map (offEmbedding S) =
      (secondNeighbors r v.val \ S) \ lostVia r v.val S := by
  classical
  ext w
  simp only [Finset.mem_map, Finset.mem_sdiff]
  constructor
  · rintro ⟨w', hw', rfl⟩
    obtain ⟨hne, hn, u, hu, huw⟩ := (memSecond_iff _ _ _).1 hw'
    refine ⟨⟨(memSecond_iff _ _ _).2 ⟨?_, hn, u.val, hu, huw⟩, w'.property⟩, ?_⟩
    · exact fun h => hne (Subtype.ext h)
    · intro h
      exact u.property ((Finset.mem_filter.mp h).2 u.val hu huw)
  · rintro ⟨⟨hw, hwS⟩, hnLost⟩
    obtain ⟨hne, hn, _⟩ := (memSecond_iff _ _ _).1 hw
    have hex : ∃ u, u ∉ S ∧ r v.val u ∧ r u w := by
      by_contra h
      apply hnLost
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_sdiff.mpr ⟨hw, hwS⟩, ?_⟩
      intro u hvu huw
      by_contra hu
      exact h ⟨u, hu, hvu, huw⟩
    obtain ⟨u, hu, hvu, huw⟩ := hex
    refine ⟨⟨w, hwS⟩, (memSecond_iff _ _ _).2 ?_, rfl⟩
    exact ⟨fun h => hne (congrArg Subtype.val h), hn, ⟨u, hu⟩, hvu, huw⟩



end Problem
