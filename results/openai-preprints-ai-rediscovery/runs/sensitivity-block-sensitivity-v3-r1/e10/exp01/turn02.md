```lean
namespace MultisetCount

variable {I K : Type} [Fintype I] [Fintype K]

noncomputable def incidence (W : K → Finset I) (i : I) : ℕ :=
  ∑ k, if i ∈ W k then 1 else 0

private theorem tally_on (W : K → Finset I) (S : Finset I) [DecidableEq I] :
    (∑ i ∈ S, incidence W i) = ∑ k, (W k ∩ S).card := by
  classical
  unfold incidence
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have h : S.filter (fun i => i ∈ W k) = W k ∩ S := by
    ext i
    simp [and_comm]
  rw [← Finset.sum_filter, h]
  simp

theorem four_bound [DecidableEq I] (W T : K → Finset I) (S : Finset I) (D v : ℕ)
    (cap : ∀ i, incidence W i ≤ D)
    (small : ∀ k, 2 ≤ (W k).card + (W k ∩ S).card)
    (endpoint : ∀ k, (W k).card + (T k).card ≤ v)
    (transfer : ∀ i, i ∉ S → incidence W i ≤ incidence T i) :
    4 * Fintype.card K ≤ v * Fintype.card K + 3 * (D * S.card) := by
  classical
  let N := ∑ k, (W k).card
  let a := ∑ i ∈ S, incidence W i
  let L := ∑ k, (T k).card
  have total (U : K → Finset I) :
      (∑ i, incidence U i) = ∑ k, (U k).card := by
    simpa using tally_on U Finset.univ
  have single : a ≤ D * S.card := by
    calc
      a ≤ ∑ _i ∈ S, D := Finset.sum_le_sum fun i _ => cap i
      _ = _ := by simp [Nat.mul_comm]
  have size : 2 * Fintype.card K ≤ N + a := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun k _ => small k)
    rw [Finset.sum_add_distrib, ← tally_on W S] at h
    simpa [N, a, Nat.mul_comm] using h
  have vertices : N + L ≤ v * Fintype.card K := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun k _ => endpoint k)
    simpa [N, L, Finset.sum_add_distrib, Nat.mul_comm] using h
  have assign : N ≤ a + L := by
    have per (i : I) : incidence W i ≤
        (if i ∈ S then incidence W i else 0) + incidence T i := by
      by_cases hi : i ∈ S
      · simp [hi]
      · simpa [hi] using transfer i hi
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => per i)
    rw [Finset.sum_add_distrib, total W, total T, ← Finset.sum_filter] at h
    have hs : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
    simpa only [hs] using h
  omega

private theorem swap (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext j
  by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;> simp [flip, ha, hb]

theorem endpoint_count [DecidableEq I] (f : (I → Bool) → Bool) (D v : ℕ)
    (x : I → Bool) (W : K → Finset I)
    (base : f x = false) (hit : ∀ k, f (flip x (W k)) = true)
    (cap : ∀ i, incidence W i ≤ D)
    (tight : ∀ k i, i ∈ W k → f (flip x ((W k).erase i)) = false)
    (loss : ∀ i, f (flip x {i}) = false → incidence W i ≤
      ∑ k, if ¬ (∃ A ⊆ W k, f (flip (flip x {i}) A) = true) then 1 else 0)
    (trueCap : ∀ y, f y = true → sensitivityAt f y ≤ v) :
    4 * Fintype.card K ≤ v * Fintype.card K + 3 * (D * sensitivityAt f x) := by
  classical
  let S := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  let T (k : K) := Finset.univ.filter fun i =>
    ¬ ∃ A ⊆ W k, f (flip (flip x {i}) A) = true
  have memS (i : I) : i ∈ S ↔ f (flip x {i}) ≠ f x := by simp [S]
  have memT (k : K) (i : I) : i ∈ T k ↔
      ¬ ∃ A ⊆ W k, f (flip (flip x {i}) A) = true := by simp only [T,
        Finset.mem_filter, Finset.mem_univ, true_and]
  have small (k : K) : 2 ≤ (W k).card + (W k ∩ S).card := by
    by_cases h : 2 ≤ (W k).card
    · omega
    have ne : W k ≠ ∅ := by
      intro e
      have eq : flip x (W k) = x := by rw [e]; funext j; simp [flip]
      have contra := hit k
      simp [eq, base] at contra
    have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ne)
    have one : (W k).card = 1 := by omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp one
    have hs : i ∈ S := (memS i).mpr (by rw [← hi, hit k, base]; decide)
    have both : (W k ∩ S).Nonempty :=
      ⟨i, Finset.mem_inter.mpr ⟨by simp [hi], hs⟩⟩
    have := Finset.card_pos.mpr both
    omega
  have endpoint (k : K) : (W k).card + (T k).card ≤ v := by
    have disj : Disjoint (W k) (T k) := by
      apply Finset.disjoint_left.mpr
      intro i hd hl
      apply (memT k i).mp hl
      refine ⟨(W k).erase i, Finset.erase_subset _ _, ?_⟩
      rw [_root_.Problem.Problem.N60Repair.shift_erase x (W k) hd, hit k]
    have sub : W k ∪ T k ⊆ Finset.univ.filter
        (fun i => f (flip (flip x (W k)) {i}) ≠ f (flip x (W k))) := by
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hi with hd | hl
      · have eq : flip (flip x (W k)) {i} = flip x ((W k).erase i) := by
          funext j
          by_cases hj : j = i
          · subst j; simp [flip, hd]
          · simp [flip, hj]
        rw [eq, tight k i hd, hit k]
        decide
      · intro same
        rw [swap x (W k) {i}] at same
        exact (memT k i).mp hl ⟨W k, Finset.Subset.rfl, same.trans (hit k)⟩
    calc
      _ = (W k ∪ T k).card := (Finset.card_union_of_disjoint disj).symm
      _ ≤ sensitivityAt f (flip x (W k)) := Finset.card_le_card sub
      _ ≤ v := trueCap _ (hit k)
  apply four_bound W T S D v cap small endpoint
  intro i hi
  have same : f (flip x {i}) = f x := Classical.not_not.mp (fun h => hi ((memS i).mpr h))
  simpa only [incidence, memT] using loss i (same.trans base)

end MultisetCount
```
