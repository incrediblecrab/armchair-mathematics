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

noncomputable def lostVia {V : Type} [Fintype V] (r : V → V → Prop)
    (v : V) (S : Finset V) : Finset V := by
  classical
  exact (secondNeighbors r v \ S).filter (fun w => ∀ u, r v u → r u w → u ∈ S)

noncomputable def gap {V : Type} [Fintype V] (r : V → V → Prop) (v : V) : ℕ :=
  (firstNeighbors r v).card - (secondNeighbors r v).card

noncomputable def redundantHits {V : Type} [Fintype V] (r : V → V → Prop)
    (v : V) (S : Finset V) : Finset V := by
  classical
  exact (firstNeighbors r v ∩ S).filter (fun x => lostVia r v {x} = ∅)

noncomputable def deletionCosts {V : Type} [Fintype V] (r : V → V → Prop)
    (v : V) (S : Finset V) : Finset V := by
  classical
  exact (secondNeighbors r v ∩ S) ∪ lostVia r v S

def PrivateTo {V : Type} (r : V → V → Prop) (v w x : V) : Prop :=
  ∀ u, r v u → r u w → u = x

noncomputable def privateCosts {V : Type} [Fintype V] (r : V → V → Prop)
    (v : V) (S : Finset V) : Finset V := by
  classical
  exact (deletionCosts r v S).filter (fun w => ∃ x ∈ S, PrivateTo r v w x)

theorem splitCard {V : Type} [DecidableEq V] (T S : Finset V) :
    (T \ S).card + (T ∩ S).card = T.card := by
  have hd : Disjoint (T \ S) (T ∩ S) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2
  have hu : (T \ S) ∪ (T ∩ S) = T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [← Finset.card_union_of_disjoint hd, hu]

theorem deletionCosts_card {V : Type} [Fintype V] (r : V → V → Prop)
    (v : V) (S : Finset V) :
    (deletionCosts r v S).card =
      (secondNeighbors r v ∩ S).card + (lostVia r v S).card := by
  classical
  apply Finset.card_union_of_disjoint
  refine Finset.disjoint_left.mpr ?_
  intro w hi hl
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hl).1).2 (Finset.mem_inter.mp hi).2

theorem dirty_hits_charge {V : Type} [Fintype V] (r : V → V → Prop)
    (v : V) (S : Finset V) :
    ((firstNeighbors r v ∩ S) \ redundantHits r v S).card ≤ (privateCosts r v S).card := by
  classical
  let D := (firstNeighbors r v ∩ S) \ redundantHits r v S
  let T := privateCosts r v S
  have lift (x : D) : ∃ w : T, r x.val w.val ∧ PrivateTo r v w.val x.val := by
    obtain ⟨hx, hnr⟩ := Finset.mem_sdiff.mp x.property
    have hxs := (Finset.mem_inter.mp hx).2
    have hn : lostVia r v {x.val} ≠ ∅ :=
      fun he => hnr (Finset.mem_filter.mpr ⟨hx, he⟩)
    obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    obtain ⟨hw', hall⟩ := Finset.mem_filter.mp hw
    have hb := (Finset.mem_sdiff.mp hw').1
    have hp : PrivateTo r v w x.val :=
      fun u hu huw => Finset.mem_singleton.mp (hall u hu huw)
    have hc : w ∈ deletionCosts r v S := by
      by_cases hs : w ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hb, hs⟩)
      · apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb, hs⟩,
          fun u hu huw => (hp u hu huw) ▸ hxs⟩
    obtain ⟨u, hu, huw⟩ := (Finset.mem_filter.mp hb).2.2.2
    exact ⟨⟨w, Finset.mem_filter.mpr ⟨hc, x.val, hxs, hp⟩⟩,
      (hp u hu huw) ▸ huw, hp⟩
  choose f hf using lift
  have hinj : Function.Injective f := by
    intro x y he
    have hx := (Finset.mem_inter.mp (Finset.mem_sdiff.mp x.property).1).1
    apply Subtype.ext
    apply (hf y).2 x.val (Finset.mem_filter.mp hx).2
    rw [← he]
    exact (hf x).1
  simpa [D, T] using Fintype.card_le_of_injective f hinj

theorem witness_redundant_bound {V : Type} [Fintype V] (r : V → V → Prop)
    (v : V) (S : Finset V)
    (hw : gap r v + (secondNeighbors r v ∩ S).card + (lostVia r v S).card ≤
      (firstNeighbors r v ∩ S).card) :
    gap r v + (deletionCosts r v S \ privateCosts r v S).card ≤
      (redundantHits r v S).card := by
  classical
  have ha := splitCard (firstNeighbors r v ∩ S) (redundantHits r v S)
  have hc := splitCard (deletionCosts r v S) (privateCosts r v S)
  have har : redundantHits r v S ⊆ firstNeighbors r v ∩ S := Finset.filter_subset _ _
  have hcp : privateCosts r v S ⊆ deletionCosts r v S := Finset.filter_subset _ _
  rw [Finset.inter_eq_right.mpr har] at ha
  rw [Finset.inter_eq_right.mpr hcp] at hc
  have hcharge := dirty_hits_charge r v S
  have hcost := deletionCosts_card r v S
  omega



end Problem
