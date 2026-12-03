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

def GoodAt {V : Type} [Fintype V] (r : V → V → Prop) (v : V) : Prop :=
  (firstNeighbors r v).card ≤ (secondNeighbors r v).card

noncomputable def gap {V : Type} [Fintype V] (r : V → V → Prop) (v : V) : ℕ :=
  (firstNeighbors r v).card - (secondNeighbors r v).card

structure MinimalBad {V : Type} [Fintype V] (r : V → V → Prop) : Prop where
  oriented : IsOriented r
  bad : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card
  smaller : ∀ (W : Type) [Fintype W] [Nonempty W] (q : W → W → Prop),
    Fintype.card W < Fintype.card V → IsOriented q → ∃ w, GoodAt q w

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

theorem good_off_iff {V : Type} [Fintype V] (r : V → V → Prop)
    (S : Finset V) (v : {x : V // x ∉ S})
    (hb : (secondNeighbors r v.val).card ≤ (firstNeighbors r v.val).card) :
    GoodAt (restrictOff r S) v ↔
      gap r v.val + (secondNeighbors r v.val ∩ S).card + (lostVia r v.val S).card ≤
        (firstNeighbors r v.val ∩ S).card := by
  classical
  have ha := congrArg Finset.card (first_map_off r S v)
  have hc := congrArg Finset.card (second_map_off r S v)
  simp only [Finset.card_map] at ha hc
  have hA := splitCard (firstNeighbors r v.val) S
  have hB := splitCard (secondNeighbors r v.val) S
  have hL := splitCard (secondNeighbors r v.val \ S) (lostVia r v.val S)
  have hsub : lostVia r v.val S ⊆ secondNeighbors r v.val \ S :=
    Finset.filter_subset _ _
  rw [Finset.inter_eq_right.mpr hsub] at hL
  unfold GoodAt gap
  omega

theorem deletion_witness {V : Type} [Fintype V] (r : V → V → Prop)
    (h : MinimalBad r) (S : Finset V) (hs : S.Nonempty) (ho : ∃ y, y ∉ S) :
    ∃ v, v ∉ S ∧
      gap r v + (secondNeighbors r v ∩ S).card + (lostVia r v S).card ≤
        (firstNeighbors r v ∩ S).card := by
  classical
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := ho
  let W := {z : V // z ∉ S}
  letI : Nonempty W := ⟨⟨y, hy⟩⟩
  have hns : ¬ Function.Surjective (offEmbedding S) := by
    intro hs'
    obtain ⟨z, hz⟩ := hs' x
    exact z.property (show z.val ∈ S from hz.symm ▸ hx)
  have hlt : Fintype.card W < Fintype.card V :=
    Fintype.card_lt_of_injective_not_surjective (offEmbedding S)
      (offEmbedding S).injective hns
  have hor : IsOriented (restrictOff r S) :=
    ⟨fun z => h.oriented.loopless z.val, fun huv hvu => h.oriented.asymmetric huv hvu⟩
  obtain ⟨v, hv⟩ := h.smaller W (restrictOff r S) hlt hor
  exact ⟨v.val, v.property, (good_off_iff r S v (h.bad v.val).le).mp hv⟩



end Problem
