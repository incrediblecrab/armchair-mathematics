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
    rw [(hboth z hvz).2] at hmem
    exact Finset.notMem_empty _ hmem
  obtain ⟨z', hne, hvz', hz'w⟩ := hp
  exact ⟨z, z', hne.symm, hvz, hzw, hvz', hz'w⟩

theorem arc_minimal_reduction (h : ¬ P) :
    ∃ (V : Type) (f : Fintype V) (_ : Nonempty V) (r : V → V → Prop),
      letI : Fintype V := f
      MinBad r ∧ ∀ v, (outGap r v = 1 ∨ outGap r v = 2) ∧
        (outGap r v = 2 →
          (∀ u, r v u → survivesVia r v u u) ∧
          (∀ w ∈ secondNeighbors r v,
            ∃ z z', z ≠ z' ∧ r v z ∧ r z w ∧ r v z' ∧ r z' w)) := by
  obtain ⟨V, f, ne, r, hm⟩ := minBad_of_not_P h
  letI : Fintype V := f
  refine ⟨V, f, ne, r, hm, ?_⟩
  intro v
  obtain ⟨hl, hh⟩ := minBad_gap_range hm v
  exact ⟨by omega, fun hg => minBad_gap_two_rigid hm hg⟩



end Problem
