```lean
namespace MutualForcing

open _root_.Problem.Problem (signedNeighbor)

variable {V : Type} [Fintype V]

def dropRel (r : V → V → Prop) (d : V) (i j : V) : Prop :=
  i ≠ d ∧ j ≠ d ∧ r i j

noncomputable def col (r : V → V → Prop) (y : V → ℤ) (j : V) : ℤ :=
  ∑ i, y i * signedNeighbor r i j

structure Away (r : V → V → Prop) (d : V) (y : V → ℤ) : Prop where
  vanish : y d = 0
  nonneg : ∀ i, 0 ≤ y i
  dual : ∀ j, col (dropRel r d) y j ≤ 0

def pairCloses (r : V → V → Prop) (d v : V) : Prop :=
  ∃ a b : V → ℤ, Away r d a ∧ Away r v b ∧
    (∃ i, 0 < a i + b i) ∧ ∀ j, col r a j + col r b j ≤ 0

private theorem second_drop (r : V → V → Prop) {d i j : V}
    (hi : i ≠ d) (hj : j ≠ d) :
    j ∈ secondNeighbors (dropRel r d) i ↔
      j ≠ i ∧ ¬ r i j ∧ ∃ k, k ≠ d ∧ r i k ∧ r k j := by
  classical
  simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, hn, k, hik, hkj⟩
    exact ⟨hne, fun h => hn ⟨hi, hj, h⟩, k, hik.2.1, hik.2.2, hkj.2.2⟩
  · rintro ⟨hne, hn, k, hk, hik, hkj⟩
    exact ⟨hne, fun h => hn h.2.2, k, ⟨hi, hk, hik⟩, ⟨hk, hj, hkj⟩⟩

private theorem entry_off (r : V → V → Prop) {d i j : V}
    (hi : i ≠ d) (hj : j ≠ d) :
    signedNeighbor r i j ≤ signedNeighbor (dropRel r d) i j := by
  classical
  have hf : j ∈ firstNeighbors (dropRel r d) i ↔ j ∈ firstNeighbors r i := by
    simp [firstNeighbors, dropRel, hi, hj]
  have hs : j ∈ secondNeighbors (dropRel r d) i → j ∈ secondNeighbors r i := by
    intro h
    obtain ⟨hne, hn, k, _, hik, hkj⟩ := (second_drop r hi hj).mp h
    simpa only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] using
      (show j ≠ i ∧ ¬ r i j ∧ ∃ u, r i u ∧ r u j from ⟨hne, hn, k, hik, hkj⟩)
  simp only [signedNeighbor, hf]
  by_cases h : j ∈ secondNeighbors (dropRel r d) i
  · simp [h, hs h]
  · by_cases s : j ∈ secondNeighbors r i <;> simp [h, s] <;> omega

private theorem entry_unchanged (r : V → V → Prop) {d i j : V}
    (hi : i ≠ d) (hj : j ≠ d) (hn : ¬ r d j) :
    signedNeighbor r i j = signedNeighbor (dropRel r d) i j := by
  classical
  have hf : j ∈ firstNeighbors (dropRel r d) i ↔ j ∈ firstNeighbors r i := by
    simp [firstNeighbors, dropRel, hi, hj]
  have hs : j ∈ secondNeighbors (dropRel r d) i ↔ j ∈ secondNeighbors r i := by
    rw [second_drop r hi hj]
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, h, k, _, hik, hkj⟩
      exact ⟨hne, h, k, hik, hkj⟩
    · rintro ⟨hne, h, k, hik, hkj⟩
      exact ⟨hne, h, k, fun he => hn (he ▸ hkj), hik, hkj⟩
  simp only [signedNeighbor, hf, hs]

private theorem col_off (r : V → V → Prop) (d : V) (y : V → ℤ)
    (hy : y d = 0) (hn : ∀ i, 0 ≤ y i) {j : V} (hj : j ≠ d) :
    col r y j ≤ col (dropRel r d) y j := by
  classical
  unfold col
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = d
  · simp [hi, hy]
  · exact mul_le_mul_of_nonneg_left (entry_off r hi hj) (hn i)

private theorem col_unchanged (r : V → V → Prop) (d : V) (y : V → ℤ)
    (hy : y d = 0) {j : V} (hj : j ≠ d) (hn : ¬ r d j) :
    col r y j = col (dropRel r d) y j := by
  classical
  unfold col
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = d
  · simp [hi, hy]
  · rw [entry_unchanged r hi hj hn]

theorem absorb_common_dual (r : V → V → Prop) {d v : V}
    (hdv : d ≠ v) (hn : ¬ r v d) (a b c : V → ℤ)
    (ha : Away r d a) (hb : Away r v b)
    (hc : Away (dropRel r v) d c) (hcv : c v = 0)
    (hpos : ∃ i, 0 < a i + b i + c i)
    (hglue : ∀ j, col r a j + col r b j + col r c j ≤ 0) :
    pairCloses r d v := by
  classical
  by_cases h : col r a d < 0
  · have hp : ∃ i, 0 < a i := by
      by_contra! hno
      have hz : a = fun _ => 0 := funext fun i => le_antisymm (hno i) (ha.nonneg i)
      simp [hz, col] at h
    refine ⟨a, fun _ => 0, ha, ⟨rfl, fun _ => le_rfl, fun _ => by simp [col]⟩,
      by simpa only [add_zero] using hp, ?_⟩
    intro j
    have hh : col r a j ≤ 0 := by
      by_cases he : j = d
      · subst j
        exact h.le
      · exact (col_off r d a ha.vanish ha.nonneg he).trans (ha.dual j)
    simpa [col] using hh
  · let z := fun i => b i + c i
    have hz (R : V → V → Prop) (j : V) : col R z j = col R b j + col R c j := by
      simp [z, col, add_mul, Finset.sum_add_distrib]
    refine ⟨a, z, ha, ⟨by simp [z, hb.vanish, hcv],
      fun i => add_nonneg (hb.nonneg i) (hc.nonneg i), ?_⟩, ?_, ?_⟩
    · intro j
      rw [hz]
      by_cases hj : j = d
      · subst j
        rw [← col_unchanged r v b hb.vanish hdv hn,
          ← col_unchanged r v c hcv hdv hn]
        linarith [hglue d]
      · exact add_nonpos (hb.dual j)
          ((col_off (dropRel r v) d c hc.vanish hc.nonneg hj).trans (hc.dual j))
    · simpa only [z, ← add_assoc] using hpos
    · intro j
      rw [hz, ← add_assoc]
      exact hglue j

theorem pairCloses_symm {r : V → V → Prop} {d v : V}
    (h : pairCloses r d v) : pairCloses r v d := by
  obtain ⟨a, b, ha, hb, ⟨i, hi⟩, hcol⟩ := h
  exact ⟨b, a, hb, ha, ⟨i, (add_comm (a i) (b i)) ▸ hi⟩,
    fun j => (add_comm (col r a j) (col r b j)) ▸ hcol j⟩

theorem common_iff_pair (r : V → V → Prop) (hr : IsOriented r)
    {d v : V} (hdv : d ≠ v) :
    (∃ a b c : V → ℤ, Away r d a ∧ Away r v b ∧
      Away (dropRel r v) d c ∧ c v = 0 ∧
      (∃ i, 0 < a i + b i + c i) ∧
      ∀ j, col r a j + col r b j + col r c j ≤ 0) ↔
    pairCloses r d v := by
  classical
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hcv, ⟨i, hi⟩, hg⟩
    by_cases h : r v d
    · have he : dropRel (dropRel r d) v = dropRel (dropRel r v) d := by
        funext j k
        apply propext
        simp only [dropRel]
        tauto
      have hc' : Away (dropRel r d) v c :=
        ⟨hcv, hc.nonneg, fun j => by rw [he]; exact hc.dual j⟩
      apply pairCloses_symm
      exact absorb_common_dual r hdv.symm (hr.asymmetric h) b a c hb ha hc' hc.vanish
        ⟨i, by linarith⟩ (fun j => by linarith [hg j])
    · exact absorb_common_dual r hdv h a b c ha hb hc hcv ⟨i, hi⟩ hg
  · rintro ⟨a, b, ha, hb, hpos, hg⟩
    refine ⟨a, b, fun _ => 0, ha, hb,
      ⟨rfl, fun _ => le_rfl, fun _ => by simp [col]⟩, rfl, ?_, ?_⟩
    · simpa only [add_zero] using hpos
    · simpa [col] using hg

end MutualForcing
```
