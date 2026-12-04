```lean
namespace LoadTransport

theorem real_budget {I K : Type} [Fintype K]
    (B : K → Finset I) (w : K → ℝ) (u v : ℕ)
    (hw : ∀ k, 0 ≤ w k)
    (cap : ∀ i, (∑ k, if i ∈ B k then w k else 0) ≤ 1)
    (budget : ∀ (D : ℕ) (m : K → ℕ),
      (∀ k, 0 < m k → 0 < w k) →
      (∀ i, (∑ k, if i ∈ B k then m k else 0) ≤ D) →
      4 * (∑ k, m k) ≤ v * (∑ k, m k) + 3 * (D * u)) :
    4 * (∑ k, w k) ≤ (v : ℝ) * (∑ k, w k) + 3 * (u : ℝ) := by
  classical
  let q : ℝ := ∑ k, w k
  change 4 * q ≤ (v : ℝ) * q + 3 * (u : ℝ)
  by_contra! bad
  have gap := sub_pos.mpr bad
  obtain ⟨D, hd⟩ := exists_nat_gt
    (4 * (Fintype.card K : ℝ) / (4 * q - ((v : ℝ) * q + 3 * (u : ℝ))))
  have large := (div_lt_iff₀ gap).mp hd
  let m (k : K) : ℕ := ⌊(D : ℝ) * w k⌋₊
  have upper (k : K) : (m k : ℝ) ≤ (D : ℝ) * w k :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg D) (hw k))
  have lower (k : K) : (D : ℝ) * w k ≤ (m k : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).le
  have supp (k : K) (hk : 0 < m k) : 0 < w k := by
    by_contra! hn
    have hz := le_antisymm hn (hw k)
    simp [m, hz] at hk
  have loadBound (i : I) : (∑ k, if i ∈ B k then m k else 0) ≤ D := by
    have cmp : (∑ k, if i ∈ B k then (m k : ℝ) else 0) ≤
        (D : ℝ) * (∑ k, if i ∈ B k then w k else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      by_cases h : i ∈ B k
      · simpa only [if_pos h] using upper k
      · simp [h]
    have bound : (∑ k, if i ∈ B k then (m k : ℝ) else 0) ≤ (D : ℝ) :=
      cmp.trans (by simpa using mul_le_mul_of_nonneg_left (cap i) (Nat.cast_nonneg D : (0:ℝ) ≤ D))
    exact_mod_cast bound
  have discrete := budget D m supp loadBound
  have realDiscrete : 4 * (∑ k, (m k : ℝ)) ≤
      (v : ℝ) * (∑ k, (m k : ℝ)) + 3 * ((D : ℝ) * (u : ℝ)) := by
    exact_mod_cast discrete
  have up : (∑ k, (m k : ℝ)) ≤ (D : ℝ) * q := by
    simpa only [q, Finset.mul_sum] using
      Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun k _ => upper k)
  have down : (D : ℝ) * q ≤ (∑ k, (m k : ℝ)) + (Fintype.card K : ℝ) := by
    simpa [q, Finset.mul_sum, Finset.sum_add_distrib] using
      Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun k _ => lower k)
  have vu := mul_le_mul_of_nonneg_left up (Nat.cast_nonneg v : (0:ℝ) ≤ v)
  nlinarith only [large, down, realDiscrete, vu]

theorem small_product (u v : ℕ) (q : ℝ) (hpos : 1 ≤ v) (hsmall : v ≤ 3)
    (h : 4 * q ≤ (v : ℝ) * q + 3 * (u : ℝ)) :
    q ≤ (u : ℝ) * (v : ℝ) := by
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  interval_cases v <;> norm_num at * <;> linarith

theorem zero_false_cap {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (h : ∀ y, f y = true → sensitivityAt f y ≤ 0) :
    ∀ x, f x = false → sensitivityAt f x ≤ 0 := by
  classical
  intro x hx
  by_contra! bad
  change 0 < (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card at bad
  obtain ⟨i, hi⟩ := Finset.card_pos.mp bad
  have diff := (Finset.mem_filter.mp hi).2
  have ht : f (flip x {i}) = true := by
    cases he : f (flip x {i}) with
    | false => exact (diff (he.trans hx.symm)).elim
    | true => rfl
  have undo : flip (flip x {i}) {i} = x := by
    funext j
    by_cases hj : j = i <;> simp [flip, hj]
  have pos : 0 < sensitivityAt f (flip x {i}) := by
    apply Finset.card_pos.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [undo, hx, ht]
    decide
  exact (not_lt_of_ge (h _ ht)) pos

end LoadTransport
```
