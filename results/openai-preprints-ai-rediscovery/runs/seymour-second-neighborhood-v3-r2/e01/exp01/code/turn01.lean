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


def cutArc {V : Type} (r : V → V → Prop) (v u : V) : V → V → Prop :=
  fun x y => r x y ∧ ¬ (x = v ∧ y = u)

def survivesVia {V : Type} (r : V → V → Prop) (v u w : V) : Prop :=
  ∃ z, z ≠ u ∧ r v z ∧ r z w

noncomputable def privateSeconds {V : Type} [Fintype V]
    (r : V → V → Prop) (v u : V) : Finset V := by
  classical
  exact (secondNeighbors r v).filter (fun w => ¬ survivesVia r v u w)

noncomputable def arcBonus {V : Type} (r : V → V → Prop) (v u : V) : ℕ := by
  classical
  exact if survivesVia r v u u then 1 else 0

theorem sn_mem {V : Type} [Fintype V] {r : V → V → Prop} {x w : V} :
    w ∈ secondNeighbors r x ↔ w ≠ x ∧ ¬ r x w ∧ ∃ z, r x z ∧ r z w := by
  classical
  simp [secondNeighbors]

theorem privateSeconds_mem {V : Type} [Fintype V] {r : V → V → Prop} {v u w : V} :
    w ∈ privateSeconds r v u ↔ w ∈ secondNeighbors r v ∧ ¬ survivesVia r v u w := by
  classical
  simp [privateSeconds]

theorem cut_oriented {V : Type} {r : V → V → Prop} (hr : IsOriented r) (v u : V) :
    IsOriented (cutArc r v u) :=
  ⟨fun x h => hr.loopless x h.1, fun h h' => hr.asymmetric h.1 h'.1⟩

theorem cut_first_other {V : Type} [Fintype V] {r : V → V → Prop} {v u x : V}
    (hx : x ≠ v) : firstNeighbors (cutArc r v u) x = firstNeighbors r x := by
  classical
  ext w
  simp [firstNeighbors, cutArc, hx]

theorem cut_second_other {V : Type} [Fintype V] {r : V → V → Prop} {v u x : V}
    (hx : x ≠ v) : secondNeighbors (cutArc r v u) x ⊆ secondNeighbors r x := by
  intro w hw
  obtain ⟨hwx, hn, z, hxz, hzw⟩ := sn_mem.mp hw
  exact sn_mem.mpr ⟨hwx, fun h => hn ⟨h, fun hh => hx hh.1⟩, z, hxz.1, hzw.1⟩

theorem cut_first_card {V : Type} [Fintype V] {r : V → V → Prop} {v u : V}
    (ha : r v u) :
    (firstNeighbors (cutArc r v u) v).card + 1 = (firstNeighbors r v).card := by
  classical
  have he : firstNeighbors (cutArc r v u) v = (firstNeighbors r v).erase u := by
    ext w
    simp [firstNeighbors, cutArc, and_comm]
  rw [he]
  apply Finset.card_erase_add_one
  simpa [firstNeighbors] using ha

theorem cut_two_step {V : Type} {r : V → V → Prop} (hr : IsOriented r) {v u w : V} :
    (∃ z, cutArc r v u v z ∧ cutArc r v u z w) ↔ survivesVia r v u w := by
  constructor
  · rintro ⟨z, hz, hzw⟩
    exact ⟨z, fun h => hz.2 ⟨rfl, h⟩, hz.1, hzw.1⟩
  · rintro ⟨z, hzu, hvz, hzw⟩
    have hzv : z ≠ v := by
      rintro rfl
      exact hr.loopless _ hvz
    exact ⟨z, ⟨hvz, fun h => hzu h.2⟩, ⟨hzw, fun h => hzv h.1⟩⟩

theorem cut_sn_mem {V : Type} [Fintype V] {r : V → V → Prop} (hr : IsOriented r)
    {v u w : V} :
    w ∈ secondNeighbors (cutArc r v u) v ↔
      w ≠ v ∧ (w ≠ u → ¬ r v w) ∧ survivesVia r v u w := by
  constructor
  · intro hw
    obtain ⟨hnv, hn, hp⟩ := sn_mem.mp hw
    exact ⟨hnv, fun hwu h => hn ⟨h, fun hh => hwu hh.2⟩, (cut_two_step hr).mp hp⟩
  · rintro ⟨hnv, hn, hp⟩
    exact sn_mem.mpr ⟨hnv, fun h => hn (fun he => h.2 ⟨rfl, he⟩) h.1,
      (cut_two_step hr).mpr hp⟩

theorem cut_second_card {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r) {v u : V} (ha : r v u) :
    (secondNeighbors (cutArc r v u) v).card + (privateSeconds r v u).card =
      (secondNeighbors r v).card + arcBonus r v u := by
  classical
  have hsub : privateSeconds r v u ⊆ secondNeighbors r v :=
    fun _ hw => (privateSeconds_mem.mp hw).1
  have he : (secondNeighbors (cutArc r v u) v).erase u =
      secondNeighbors r v \ privateSeconds r v u := by
    ext w
    rw [Finset.mem_erase, cut_sn_mem hr, Finset.mem_sdiff, privateSeconds_mem]
    constructor
    · rintro ⟨hwu, hwv, hn, hp⟩
      have hpath : ∃ z, r v z ∧ r z w := by
        obtain ⟨z, _, hvz, hzw⟩ := hp
        exact ⟨z, hvz, hzw⟩
      exact ⟨sn_mem.mpr ⟨hwv, hn hwu, hpath⟩, fun h => h.2 hp⟩
    · rintro ⟨hw, hn⟩
      have hh := sn_mem.mp hw
      have hwu : w ≠ u := by
        rintro rfl
        exact hh.2.1 ha
      refine ⟨hwu, hh.1, fun _ => hh.2.1, ?_⟩
      by_contra h
      exact hn ⟨hw, h⟩
  have hb : u ∈ secondNeighbors (cutArc r v u) v ↔ survivesVia r v u u := by
    have huv : u ≠ v := by
      rintro rfl
      exact hr.loopless _ ha
    rw [cut_sn_mem hr]
    simp [huv]
  have hc := Finset.card_sdiff_of_subset hsub
  rw [← he] at hc
  have hle := Finset.card_le_card hsub
  by_cases h : survivesVia r v u u
  · have hcard := Finset.card_erase_add_one (hb.mpr h)
    rw [arcBonus, if_pos h]
    omega
  · have hnot : u ∉ secondNeighbors (cutArc r v u) v := fun hu => h (hb.mp hu)
    rw [Finset.erase_eq_of_notMem hnot] at hc
    rw [arcBonus, if_neg h]
    omega



end Problem
