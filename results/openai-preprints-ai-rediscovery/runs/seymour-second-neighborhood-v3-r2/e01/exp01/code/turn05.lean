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

noncomputable def outGap {V : Type} [Fintype V] (r : V → V → Prop) (v : V) : ℕ :=
  (firstNeighbors r v).card - (secondNeighbors r v).card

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

theorem fn_mem {V : Type} [Fintype V] {r : V → V → Prop} {x w : V} :
    w ∈ firstNeighbors r x ↔ r x w := by
  classical
  simp [firstNeighbors]

theorem sn_mem {V : Type} [Fintype V] {r : V → V → Prop} {x w : V} :
    w ∈ secondNeighbors r x ↔ w ≠ x ∧ ¬ r x w ∧ ∃ z, r x z ∧ r z w := by
  classical
  simp [secondNeighbors]

def keepRow {V : Type} (r : V → V → Prop) (v : V) (S : Finset V) : V → V → Prop :=
  fun x y => r x y ∧ (x = v → y ∈ S)

noncomputable def closedRowImage {V : Type} [Fintype V]
    (r : V → V → Prop) (S : Finset V) : Finset V := by
  classical
  exact S ∪ S.biUnion (firstNeighbors r)

theorem closedRow_mem {V : Type} [Fintype V] {r : V → V → Prop} {S : Finset V} {w : V} :
    w ∈ closedRowImage r S ↔ w ∈ S ∨ ∃ z ∈ S, r z w := by
  classical
  simp [closedRowImage, Finset.mem_biUnion, firstNeighbors]

theorem closedRow_mono {V : Type} [Fintype V] {r : V → V → Prop} {S T : Finset V}
    (h : S ⊆ T) : closedRowImage r S ⊆ closedRowImage r T := by
  intro w hw
  rcases closedRow_mem.mp hw with hs | ⟨z, hz, hzw⟩
  · exact closedRow_mem.mpr (Or.inl (h hs))
  · exact closedRow_mem.mpr (Or.inr ⟨z, h hz, hzw⟩)

theorem keep_first {V : Type} [Fintype V] {r : V → V → Prop} {v : V} {S : Finset V}
    (hS : S ⊆ firstNeighbors r v) : firstNeighbors (keepRow r v S) v = S := by
  ext w
  rw [fn_mem]
  exact ⟨fun h => h.2 rfl, fun hw => ⟨fn_mem.mp (hS hw), fun _ => hw⟩⟩

theorem keep_second {V : Type} [Fintype V] [DecidableEq V] {r : V → V → Prop}
    (hr : IsOriented r) {v : V} {S : Finset V} (hS : S ⊆ firstNeighbors r v) :
    secondNeighbors (keepRow r v S) v = closedRowImage r S \ S := by
  ext w
  rw [sn_mem, Finset.mem_sdiff, closedRow_mem]
  constructor
  · rintro ⟨_, hn, z, hz, hzw⟩
    exact ⟨Or.inr ⟨z, hz.2 rfl, hzw.1⟩,
      fun h => hn ⟨fn_mem.mp (hS h), fun _ => h⟩⟩
  · rintro ⟨hw, hn⟩
    rcases hw with h | ⟨z, hz, hzw⟩
    · exact (hn h).elim
    · have hvz := fn_mem.mp (hS hz)
      have hzv : z ≠ v := by
        rintro rfl
        exact hr.loopless _ hvz
      have hwv : w ≠ v := by
        rintro rfl
        exact hr.asymmetric hvz hzw
      exact ⟨hwv, fun h => hn (h.2 rfl), z, ⟨hvz, fun _ => hz⟩,
        ⟨hzw, fun h => (hzv h).elim⟩⟩

theorem closed_first_card {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r) (v : V) :
    (closedRowImage r (firstNeighbors r v)).card =
      (firstNeighbors r v).card + (secondNeighbors r v).card := by
  classical
  have hk : keepRow r v (firstNeighbors r v) = r := by
    funext x y
    apply propext
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      intro hx
      subst x
      exact fn_mem.mpr h
  have hid : firstNeighbors r v ⊆ firstNeighbors r v := fun _ h => h
  have hsec := keep_second hr hid
  rw [hk] at hsec
  have hi : firstNeighbors r v ⊆ closedRowImage r (firstNeighbors r v) :=
    fun _ h => closedRow_mem.mpr (Or.inl h)
  have hc := Finset.card_sdiff_of_subset hi
  rw [← hsec] at hc
  have hle := Finset.card_le_card hi
  omega

theorem minBad_row_expansion {V : Type} [Fintype V] {r : V → V → Prop} {v : V}
    (hm : MinBad r) {S : Finset V} (hS : S ⊂ firstNeighbors r v) :
    2 * S.card ≤ (closedRowImage r S).card := by
  classical
  have hs : IsOriented (keepRow r v S) :=
    ⟨fun x h => hm.1.loopless x h.1, fun h h' => hm.1.asymmetric h.1 h'.1⟩
  have hf := keep_first hS.1
  have hg : (firstNeighbors (keepRow r v S) v).card ≤
      (secondNeighbors (keepRow r v S) v).card := by
    apply minBad_row_repair (v := v) hm hs
    · rw [hf]
      exact Finset.card_lt_card hS
    · intro x hx
      ext w
      simp [firstNeighbors, keepRow, hx]
    · intro x hx w hw
      obtain ⟨hwx, hn, z, hxz, hzw⟩ := sn_mem.mp hw
      exact sn_mem.mpr ⟨hwx, fun h => hn ⟨h, fun h' => (hx h').elim⟩,
        z, hxz.1, hzw.1⟩
  rw [hf, keep_second hm.1 hS.1] at hg
  have hi : S ⊆ closedRowImage r S := fun _ h => closedRow_mem.mpr (Or.inl h)
  have hc := Finset.card_sdiff_of_subset hi
  have hle := Finset.card_le_card hi
  omega

theorem minBad_loss_budget {V : Type} [Fintype V] [DecidableEq V]
    {r : V → V → Prop} {v : V} (hm : MinBad r) {S : Finset V}
    (hS : S ⊂ firstNeighbors r v) :
    outGap r v + (closedRowImage r (firstNeighbors r v) \ closedRowImage r S).card ≤
      2 * (firstNeighbors r v \ S).card := by
  have hi := closedRow_mono (r := r) hS.1
  have him := Finset.card_le_card hi
  have hle := Finset.card_le_card hS.1
  have hx := minBad_row_expansion hm hS
  have hb := hm.2.1 v
  rw [Finset.card_sdiff_of_subset hi, Finset.card_sdiff_of_subset hS.1,
    closed_first_card hm.1 v]
  rw [closed_first_card hm.1 v] at him
  unfold outGap
  omega

theorem minBad_quota_Hall {V : Type} [Fintype V] {r : V → V → Prop}
    (hm : MinBad r) (v : V) (q : V → ℕ)
    (hcap : ∀ u ∈ firstNeighbors r v, q u ≤ 2)
    (htotal : (∑ u ∈ firstNeighbors r v, q u) ≤
      (firstNeighbors r v).card + (secondNeighbors r v).card)
    {S : Finset V} (hS : S ⊆ firstNeighbors r v) :
    (∑ u ∈ S, q u) ≤ (closedRowImage r S).card := by
  classical
  by_cases he : S = firstNeighbors r v
  · subst S
    rw [closed_first_card hm.1 v]
    exact htotal
  · have hlt : S ⊂ firstNeighbors r v :=
      lt_of_le_of_ne (show S ≤ firstNeighbors r v from hS) he
    calc
      (∑ u ∈ S, q u) ≤ ∑ _u ∈ S, (2 : ℕ) :=
        Finset.sum_le_sum fun u hu => hcap u (hS hu)
      _ = 2 * S.card := by simp [nsmul_eq_mul, Nat.mul_comm]
      _ ≤ _ := minBad_row_expansion hm hlt



end Problem
