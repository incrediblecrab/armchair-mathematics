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


noncomputable def outGap {V : Type} [Fintype V] (r : V → V → Prop) (v : V) : ℕ :=
  (firstNeighbors r v).card - (secondNeighbors r v).card

theorem minBad_cut_good {V : Type} [Fintype V] {r : V → V → Prop} {v u : V}
    (hm : MinBad r) (ha : r v u) :
    (firstNeighbors (cutArc r v u) v).card ≤ (secondNeighbors (cutArc r v u) v).card := by
  apply minBad_row_repair (v := v) hm (cut_oriented hm.1 v u)
  · have hf := cut_first_card ha
    omega
  · intro x hx
    exact cut_first_other hx
  · intro x hx
    exact cut_second_other hx

theorem arcBonus_le_one {V : Type} (r : V → V → Prop) (v u : V) :
    arcBonus r v u ≤ 1 := by
  classical
  unfold arcBonus
  split <;> omega

theorem minBad_arc_ineq {V : Type} [Fintype V] {r : V → V → Prop} {v u : V}
    (hm : MinBad r) (ha : r v u) :
    outGap r v + (privateSeconds r v u).card ≤ 1 + arcBonus r v u := by
  have hh := minBad_cut_good hm ha
  have hf := cut_first_card ha
  have hs := cut_second_card hm.1 ha
  have hb := hm.2.1 v
  unfold outGap
  omega

theorem minBad_gap_range {V : Type} [Fintype V] {r : V → V → Prop}
    (hm : MinBad r) (v : V) : 1 ≤ outGap r v ∧ outGap r v ≤ 2 := by
  classical
  have hb := hm.2.1 v
  have hd : 0 < (firstNeighbors r v).card := lt_of_le_of_lt (Nat.zero_le _) hb
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hd
  have ha : r v u := by simpa [firstNeighbors] using hu
  have hi := minBad_arc_ineq hm ha
  have he := arcBonus_le_one r v u
  unfold outGap at hi ⊢
  constructor <;> omega

theorem minBad_gap_two_rigid {V : Type} [Fintype V] {r : V → V → Prop} {v : V}
    (hm : MinBad r) (hg : outGap r v = 2) :
    (∀ u, r v u → survivesVia r v u u) ∧
    (∀ w ∈ secondNeighbors r v, ∃ z z', z ≠ z' ∧ r v z ∧ r z w ∧ r v z' ∧ r z' w) := by
  classical
  have hboth : ∀ u, r v u → survivesVia r v u u ∧ privateSeconds r v u = ∅ := by
    intro u ha
    have hi := minBad_arc_ineq hm ha
    rw [hg] at hi
    have he := arcBonus_le_one r v u
    have hz : (privateSeconds r v u).card = 0 := by omega
    refine ⟨?_, Finset.card_eq_zero.mp hz⟩
    by_contra hn
    have he0 : arcBonus r v u = 0 := by simp [arcBonus, hn]
    omega
  refine ⟨fun u ha => (hboth u ha).1, ?_⟩
  intro w hw
  obtain ⟨z, hvz, hzw⟩ := (sn_mem.mp hw).2.2
  have hp : survivesVia r v z w := by
    by_contra hn
    have hmem := privateSeconds_mem.mpr ⟨hw, hn⟩
    simpa [(hboth z hvz).2] using hmem
  obtain ⟨z', hne, hvz', hz'w⟩ := hp
  exact ⟨z, z', hne.symm, hvz, hzw, hvz', hz'w⟩



end Problem
