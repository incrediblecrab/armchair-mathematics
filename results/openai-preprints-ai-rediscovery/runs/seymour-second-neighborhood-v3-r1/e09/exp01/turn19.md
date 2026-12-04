```lean
namespace LayerThinning

open _root_.Problem.Problem

variable {I : Type} [Fintype I]

private theorem threshold_total (v x : I → ℕ) (n : ℕ) (hn : ∀ j, v j ≤ n) :
    (∑ t ∈ Finset.range n, (Finset.univ.filter (fun j => t < v j)).sum x) =
      ∑ j, v j * x j := by
  classical
  have line (k d a : ℕ) :
      (∑ t ∈ Finset.range k, if t < d then a else 0) = min k d * a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases h : k < d
      · rw [if_pos h, min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h), Nat.succ_mul]
      · have hd : d ≤ k := le_of_not_gt h
        rw [if_neg h, min_eq_right hd, min_eq_right (hd.trans (Nat.le_succ k)), add_zero]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    (line n (v j) (x j)).trans (by rw [min_eq_right (hn j)])

theorem thin_rows (d e : I → I → ℕ) (n : ℕ)
    (hd : ∀ i j, d i j ≤ n) (he : ∀ i j, e i j ≤ n)
    (hzero : ∀ i, d i i = 0)
    (hone : ∀ i j, 0 < d i j → d j i = 0)
    (hdirect : ∀ i j, d i j ≤ e i j)
    (hpath : ∀ i k j, 0 < d k j → d i k ≤ e i j)
    (x : I → ℕ) (hg : ∀ i, (∑ j, e i j * x j) < 2 * ∑ j, d i j * x j) :
    ∃ r : I → I → Prop, IsOriented r ∧ (∀ i j, r i j → 0 < d i j) ∧
      ∀ i, (secondNeighbors r i).sum x < (firstNeighbors r i).sum x := by
  classical
  have pick (i : I) : ∃ t : ℕ,
      (Finset.univ.filter (fun j => t < e i j)).sum x <
        2 * (Finset.univ.filter (fun j => t < d i j)).sum x := by
    by_contra! h
    have hh := Finset.sum_le_sum (s := Finset.range n) (fun t _ => h t)
    rw [← Finset.mul_sum, threshold_total (d i) x n (hd i),
      threshold_total (e i) x n (he i)] at hh
    exact (hg i).not_ge hh
  choose t ht using pick
  let r (i j : I) := t i < d i j
  have pos {i j : I} (h : r i j) : 0 < d i j := (Nat.zero_le (t i)).trans_lt h
  have hr : IsOriented r := by
    constructor
    · intro i h
      have hp := pos h
      rw [hzero i] at hp
      exact (lt_irrefl _) hp
    · intro i j h h'
      have hp := pos h'
      rw [hone i j (pos h)] at hp
      exact (lt_irrefl _) hp
  refine ⟨r,hr,fun _ _ h => pos h,fun i => ?_⟩
  let S := Finset.univ.filter (fun j => t i < e i j)
  have mf {j : I} : j ∈ firstNeighbors r i ↔ r i j := by simp [firstNeighbors]
  have ms {j : I} : j ∈ secondNeighbors r i ↔
      j ≠ i ∧ ¬ r i j ∧ ∃ k, r i k ∧ r k j := by
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  have sub : firstNeighbors r i ∪ secondNeighbors r i ⊆ S := by
    intro j hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hj with hf | hs
    · exact lt_of_lt_of_le (mf.mp hf) (hdirect i j)
    · obtain ⟨k,hik,hkj⟩ := (ms.mp hs).2.2
      exact lt_of_lt_of_le hik (hpath i k j (pos hkj))
  have dis : Disjoint (firstNeighbors r i) (secondNeighbors r i) :=
    Finset.disjoint_left.mpr fun _ hf hs => (ms.mp hs).2.1 (mf.mp hf)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := x) sub
    (fun j _ _ => Nat.zero_le (x j))
  rw [Finset.sum_union dis] at hsum
  have eqF : Finset.univ.filter (fun j => t i < d i j) = firstNeighbors r i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mf, r]
  have hh := ht i
  rw [eqF] at hh
  change S.sum x < 2 * (firstNeighbors r i).sum x at hh
  omega

variable {G : Type} [Fintype G] [AddCommGroup G]

theorem one_way_thinning (A T : I → I → Finset G)
    (direct : ∀ i j, A i j ⊆ T i j)
    (step : ∀ {i k j a b}, a ∈ A i k → b ∈ A k j → a+b ∈ T i j)
    (oneWay : ∀ i j, i ≠ j → (A i j).Nonempty → A j i = ∅)
    (diag : ∀ i, CollisionCover.gap A T i i ≤ 0)
    (x : I → ℕ) (hg : ∀ i, 0 < ∑ j, CollisionCover.gap A T i j * (x j : ℤ)) :
    ∃ r : I → I → Prop, IsOriented r ∧
      (∀ i j, r i j → i ≠ j ∧ (A i j).Nonempty) ∧
      ∀ i, (secondNeighbors r i).sum x < (firstNeighbors r i).sum x := by
  classical
  let d (i j : I) : ℕ := if i = j then 0 else (A i j).card
  let e (i j : I) : ℕ := if i = j then 0 else (T i j).card
  have active {i j : I} (h : 0 < d i j) : i ≠ j ∧ (A i j).Nonempty := by
    by_cases eq : i = j
    · simp [d,eq] at h
    · exact ⟨eq, Finset.card_pos.mp (by simpa [d,eq] using h)⟩
  have rev (i j : I) (h : 0 < d i j) : d j i = 0 := by
    obtain ⟨hne,ha⟩ := active h
    simp [d,oneWay i j hne ha]
  have hdirect (i j : I) : d i j ≤ e i j := by
    by_cases h : i = j
    · simp [d,e,h]
    · simpa [d,e,h] using Finset.card_le_card (direct i j)
  have hpath (i k j : I) (h : 0 < d k j) : d i k ≤ e i j := by
    obtain ⟨hkj,ha⟩ := active h
    by_cases hik : i = k
    · simp [d,hik]
    by_cases hij : i = j
    · subst j
      simp [d,e,oneWay k i hkj ha]
    · simpa only [d,e,if_neg hik,if_neg hij] using
        (CollisionCover.path_card (A := A) (T := T) (i := i) (k := k) (j := j) @step ha)
  have bound (Z : I → I → Finset G) (i j : I) :
      (if i=j then 0 else (Z i j).card) ≤ Fintype.card G := by
    split_ifs
    · exact Nat.zero_le _
    · exact Finset.card_le_univ _
  have entry (i j : I) :
      CollisionCover.gap A T i j * (x j : ℤ) ≤
        2 * ((d i j * x j : ℕ) : ℤ) - ((e i j * x j : ℕ) : ℤ) := by
    by_cases h : i = j
    · subst j
      simpa [d,e] using mul_nonpos_of_nonpos_of_nonneg (diag i)
        (Nat.cast_nonneg (x i) : (0 : ℤ) ≤ (x i : ℤ))
    · simp [CollisionCover.gap,d,e,h,sub_mul,mul_assoc]
  have gaps (i : I) : (∑ j, e i j * x j) < 2 * ∑ j, d i j * x j := by
    have hh := (hg i).trans_le (Finset.sum_le_sum fun j _ => entry i j)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_pos] at hh
    exact_mod_cast hh
  obtain ⟨r,hr,hs,hg'⟩ := thin_rows d e (Fintype.card G) (bound A) (bound T)
    (fun i => by simp [d]) rev hdirect hpath x gaps
  exact ⟨r,hr,fun i j h => active (hs i j h),hg'⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem internal6 :
    ∀ s ∈ (Finset.univ : Finset (Fin 6)).powerset,
      (∀ a ∈ s, ∀ b ∈ s, a+b ≠ 0) →
      2*s.card ≤ (s ∪ s.biUnion (fun a => s.image (fun b => a+b))).card := by
  decide

theorem one_way_six (A T : I → I → Finset (Fin 6))
    (direct : ∀ i j, A i j ⊆ T i j)
    (step : ∀ {i k j a b}, a ∈ A i k → b ∈ A k j → a+b ∈ T i j)
    (oneWay : ∀ i j, i ≠ j → (A i j).Nonempty → A j i = ∅)
    (internal : ∀ i a, a ∈ A i i → ∀ b ∈ A i i, a+b ≠ 0)
    (x : I → ℕ) (hg : ∀ i, 0 < ∑ j, CollisionCover.gap A T i j * (x j : ℤ)) :
    ∃ r : I → I → Prop, IsOriented r ∧
      (∀ i j, r i j → i ≠ j ∧ (A i j).Nonempty) ∧
      ∀ i, (secondNeighbors r i).sum x < (firstNeighbors r i).sum x := by
  apply one_way_thinning A T direct @step oneWay _ x hg
  intro i
  have hc := internal6 (A i i) (Finset.mem_powerset.mpr (Finset.subset_univ _)) (internal i)
  have sub : A i i ∪ (A i i).biUnion (fun a => (A i i).image (fun b => a+b)) ⊆ T i i := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact direct i i h
    · obtain ⟨a,ha,hm⟩ := Finset.mem_biUnion.mp h
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hm
      exact step ha hb
  have hh := hc.trans (Finset.card_le_card sub)
  change 2 * ((A i i).card : ℤ) - ((T i i).card : ℤ) ≤ 0
  omega

end LayerThinning
```
