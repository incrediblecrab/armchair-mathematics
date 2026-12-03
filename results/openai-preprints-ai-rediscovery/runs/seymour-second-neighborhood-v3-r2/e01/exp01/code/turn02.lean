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


noncomputable def arcCount {V : Type} [Fintype V] (r : V → V → Prop) : ℕ :=
  ∑ x : V, (firstNeighbors r x).card

def AllBad {V : Type} [Fintype V] (r : V → V → Prop) : Prop :=
  ∀ x, (secondNeighbors r x).card < (firstNeighbors r x).card

def MinBad {V : Type} [Fintype V] (r : V → V → Prop) : Prop :=
  IsOriented r ∧ AllBad r ∧
    ∀ s : V → V → Prop, IsOriented s → AllBad s → arcCount r ≤ arcCount s

theorem exists_minBad {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r) (hb : AllBad r) : ∃ s : V → V → Prop, MinBad s := by
  classical
  have ex : ∃ n : ℕ, ∃ s : V → V → Prop,
      IsOriented s ∧ AllBad s ∧ arcCount s = n := ⟨_, r, hr, hb, rfl⟩
  obtain ⟨s, hs, hbad, hn⟩ := Nat.find_spec ex
  refine ⟨s, hs, hbad, ?_⟩
  intro t ht htb
  rw [hn]
  exact Nat.find_min' ex ⟨t, ht, htb, rfl⟩

theorem minBad_of_not_P (h : ¬ P) :
    ∃ (V : Type) (f : Fintype V) (_ : Nonempty V) (r : V → V → Prop),
      @MinBad V f r := by
  classical
  by_contra hnone
  apply h
  intro V f ne r hr
  by_contra hno
  have hb : AllBad r := fun v => lt_of_not_ge (fun hv => hno ⟨v, hv⟩)
  obtain ⟨s, hs⟩ := exists_minBad hr hb
  exact hnone ⟨V, f, ne, s, hs⟩

theorem arcCount_row_lt {V : Type} [Fintype V] {r s : V → V → Prop} {v : V}
    (hv : (firstNeighbors s v).card < (firstNeighbors r v).card)
    (ho : ∀ x, x ≠ v → firstNeighbors s x = firstNeighbors r x) :
    arcCount s < arcCount r := by
  classical
  unfold arcCount
  apply Finset.sum_lt_sum
  · intro x _
    by_cases hx : x = v
    · subst x
      exact hv.le
    · exact le_of_eq (congrArg Finset.card (ho x hx))
  · exact ⟨v, Finset.mem_univ _, hv⟩

theorem minBad_row_repair {V : Type} [Fintype V] {r s : V → V → Prop} {v : V}
    (hm : MinBad r) (hs : IsOriented s)
    (hv : (firstNeighbors s v).card < (firstNeighbors r v).card)
    (ho : ∀ x, x ≠ v → firstNeighbors s x = firstNeighbors r x)
    (hsub : ∀ x, x ≠ v → secondNeighbors s x ⊆ secondNeighbors r x) :
    (firstNeighbors s v).card ≤ (secondNeighbors s v).card := by
  by_contra h
  have hb : AllBad s := by
    intro x
    by_cases hx : x = v
    · subst x
      exact lt_of_not_ge h
    · rw [ho x hx]
      exact lt_of_le_of_lt (Finset.card_le_card (hsub x hx)) (hm.2.1 x)
  exact (not_lt_of_ge (hm.2.2 s hs hb)) (arcCount_row_lt hv ho)



end Problem
