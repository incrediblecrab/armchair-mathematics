```lean
namespace SparsePeel

/-- The cumulative peeling thresholds (the ordered magnitudes, padded with zero)
give a common Lipschitz list containing every signed coordinate value. The index
type of the original coordinates need not be finite. -/
theorem signed_peel_levels {X I : Type*} [PseudoMetricSpace X]
    (s : ℕ) (v : X → I → ℝ) (A : X → Finset I)
    (card : ∀ x, (A x).card ≤ s)
    (outside : ∀ x i, i ∉ A x → v x i = 0)
    (coord : ∀ x y i, |v x i - v y i| ≤ dist x y) :
    ∃ F : Option (Fin s × Bool) → X → ℝ,
      (∀ j x y, |F j x - F j y| ≤ dist x y) ∧
      ∀ x i, ∃ j, F j x = v x i := by
  classical
  let mag (x : X) (i : I) := |v x i|
  let band (x : X) (r : ℝ) := (A x).filter fun i => r ≤ mag x i
  let cand (k : Fin s) (x : X) := insert (0 : ℝ)
    (((A x).filter fun i => k.val < (band x (mag x i)).card).image (mag x))
  have ne (k : Fin s) (x : X) : (cand k x).Nonempty :=
    ⟨0, Finset.mem_insert_self ..⟩
  let top (k : Fin s) (x : X) := (cand k x).max' (ne k x)
  have nonneg (k : Fin s) (x : X) : 0 ≤ top k x :=
    Finset.le_max' _ _ (Finset.mem_insert_self ..)
  have tally (k : Fin s) (x : X) (hp : 0 < top k x) :
      k.val < (band x (top k x)).card := by
    have hm : top k x ∈ cand k x := Finset.max'_mem _ _
    rcases Finset.mem_insert.mp hm with he | hmem
    · exact (hp.ne' he).elim
    · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hmem
      rw [← he]
      exact (Finset.mem_filter.mp hi).2
  have dominate (k : Fin s) (x : X) (r : ℝ) (hm : k.val < (band x r).card) :
      r ≤ top k x := by
    have hne : (band x r).Nonempty :=
      Finset.card_pos.mp ((Nat.zero_le k.val).trans_lt hm)
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (band x r) (mag x) hne
    have sub : band x r ⊆ band x (mag x i) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, hmin j hj⟩
    have hgood : mag x i ∈ cand k x :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hi).1, hm.trans_le (Finset.card_le_card sub)⟩))
    exact (Finset.mem_filter.mp hi).2.trans (Finset.le_max' _ _ hgood)
  have magLip (x y : X) (i : I) : mag x i ≤ mag y i + dist x y := by
    have h := abs_add_le (v x i - v y i) (v y i)
    rw [sub_add_cancel] at h
    dsimp only [mag]
    linarith only [h, coord x y i]
  have shift (k : Fin s) (x y : X) : top k x ≤ top k y + dist x y := by
    by_cases close : dist x y < top k x
    · let r := top k x - dist x y
      have hr : 0 < r := sub_pos.mpr close
      have sub : band x (top k x) ⊆ band y r := by
        intro i hi
        have hmag : r ≤ mag y i := by
          dsimp only [r]
          linarith only [(Finset.mem_filter.mp hi).2, magLip x y i]
        apply Finset.mem_filter.mpr
        refine ⟨?_, hmag⟩
        by_contra h
        have hz : mag y i = 0 := by simp [mag, outside y i h]
        linarith only [hr, hmag, hz]
      have h := dominate k y r
        ((tally k x (dist_nonneg.trans_lt close)).trans_le (Finset.card_le_card sub))
      dsimp only [r] at h
      linarith only [h]
    · linarith only [le_of_not_gt close, nonneg k y]
  have lip (k : Fin s) (x y : X) : |top k x - top k y| ≤ dist x y := by
    have h := shift k y x
    rw [dist_comm y x] at h
    exact abs_le.mpr ⟨by linarith only [h], by linarith only [shift k x y]⟩
  have attained (x : X) (i : I) (hn : v x i ≠ 0) : ∃ k, top k x = mag x i := by
    have hi : i ∈ A x := by
      by_contra h
      exact hn (outside x i h)
    let G := (A x).filter fun j => mag x i < mag x j
    have hiG : i ∉ G := by simp [G]
    have sub : insert i G ⊆ band x (mag x i) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with he | hG
      · subst j
        exact Finset.mem_filter.mpr ⟨hi, le_rfl⟩
      · obtain ⟨hjA, hgt⟩ := Finset.mem_filter.mp hG
        exact Finset.mem_filter.mpr ⟨hjA, hgt.le⟩
    have count : G.card + 1 ≤ (band x (mag x i)).card := by
      simpa only [Finset.card_insert_of_notMem hiG] using Finset.card_le_card sub
    have cap : (band x (mag x i)).card ≤ s :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (card x)
    let k : Fin s := ⟨G.card, by omega⟩
    refine ⟨k, le_antisymm ?_ (dominate k x _ count)⟩
    by_contra! h
    have sub' : band x (top k x) ⊆ G := by
      intro j hj
      obtain ⟨hjA, hjm⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hjA, h.trans_le hjm⟩
    have hk := tally k x ((abs_nonneg (v x i)).trans_lt h)
    exact (Nat.not_lt_of_ge (Finset.card_le_card sub')) hk
  let F : Option (Fin s × Bool) → X → ℝ
    | none => fun _ => 0
    | some (k, false) => top k
    | some (k, true) => fun x => -top k x
  refine ⟨F, ?_, ?_⟩
  · intro j x y
    rcases j with _ | ⟨k, b⟩
    · simpa [F] using (dist_nonneg : 0 ≤ dist x y)
    · cases b with
      | false => exact lip k x y
      | true =>
        change | -top k x - -top k y| ≤ dist x y
        rw [neg_sub_neg, abs_sub_comm]
        exact lip k x y
  · intro x i
    by_cases hz : v x i = 0
    · exact ⟨none, hz.symm⟩
    obtain ⟨k, hk⟩ := attained x i hz
    change top k x = |v x i| at hk
    rcases lt_or_gt_of_ne hz with hn | hp
    · refine ⟨some (k, true), ?_⟩
      change -top k x = v x i
      rw [hk, abs_of_neg hn, neg_neg]
    · exact ⟨some (k, false), hk.trans (abs_of_pos hp)⟩

/-- Instead of propagating distortion one peeling step at a time, use gaps
between *any two* signed cumulative thresholds. If the threshold coordinates
miss a pair, one gap is at the scale of that pair at both endpoints. -/
theorem peel_gap_dichotomy {J : Type*} (P Q : J → ℝ) (j k : J) :
    (∃ i, |P j - Q k| ≤ 4 * |P i - Q i|) ∨
      (3/4 : ℝ)*|P j - Q k| ≤ min |P j - P k| |Q j - Q k| ∧
      max |P j - P k| |Q j - Q k| ≤ (5/4 : ℝ)*|P j - Q k| := by
  by_cases H : ∃ i, |P j - Q k| ≤ 4 * |P i - Q i|
  · exact Or.inl H
  right
  have small (i : J) : 4 * |P i - Q i| < |P j - Q k| :=
    lt_of_not_ge (fun h => H ⟨i,h⟩)
  have loP := abs_sub_le (P j) (P k) (Q k)
  have loQ := abs_sub_le (P j) (Q j) (Q k)
  have hiP := abs_sub_le (P j) (Q k) (P k)
  rw [abs_sub_comm (Q k) (P k)] at hiP
  have hiQ := abs_sub_le (Q j) (P j) (Q k)
  rw [abs_sub_comm (Q j) (P j)] at hiQ
  exact ⟨le_min (by linarith only [loP, small k]) (by linarith only [loQ, small j]),
    max_le (by linarith only [hiP, small k]) (by linarith only [hiQ, small j])⟩

end SparsePeel
```
