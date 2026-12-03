```lean
namespace CloneFloor

open _root_.Problem.Problem (signedNeighbor)

abbrev coeff {V : Type} [Fintype V] (r : V → V → Prop) (a b : V) : ℚ :=
  (signedNeighbor r a b : ℚ)

private theorem coeff_bounds {V : Type} [Fintype V] (r : V → V → Prop) (a b : V) :
    -1 ≤ coeff r a b ∧ coeff r a b ≤ 1 := by
  classical
  unfold coeff signedNeighbor
  split_ifs <;> norm_num

private theorem coeff_arc {V : Type} [Fintype V] {r : V → V → Prop} {a b : V}
    (h : r a b) : coeff r a b = 1 := by
  classical
  simp [coeff, signedNeighbor, firstNeighbors, secondNeighbors, h]

private theorem coeff_nonarc {V : Type} [Fintype V] {r : V → V → Prop} {a b : V}
    (h : ¬ r a b) : coeff r a b ≤ 0 := by
  classical
  have hn : b ∉ firstNeighbors r a := by simpa [firstNeighbors] using h
  simp only [coeff, signedNeighbor, if_neg hn]
  split_ifs <;> norm_num

private theorem three_le_sum {V : Type} [Fintype V] (f : V → ℚ) (hf : ∀ t, 0 ≤ f t)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f a + f b + f c ≤ ∑ t, f t := by
  classical
  calc
    _ = ∑ t ∈ ({a, b, c} : Finset V), f t := by simp [hab, hac, hbc, add_assoc]
    _ ≤ ∑ t, f t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _ => hf t)

theorem inverse_row_floor {V : Type} [Fintype V] {r : V → V → Prop} (hr : IsOriented r)
    (j : V) (w : V → ℚ) (hw : ∀ t, 0 ≤ w t)
    (diag : (∑ t, w t * coeff r t j) = 1)
    (off : ∀ k, j ≠ k → (∑ t, w t * coeff r t k) = 0)
    (succ : ∃ k, r j k)
    (half : ∀ i, r i j → 1 ≤ 2 * w i)
    (whole : ∀ i, r i j → (¬ ∃ k, r i k ∧ r k j) → 1 ≤ w i) :
    2 ≤ ∑ t, w t := by
  classical
  have total (k : V) (s : ℚ) :
      (∑ t, w t * (1 + s * coeff r t k)) =
        (∑ t, w t) + s * (∑ t, w t * coeff r t k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have single (i : V) (hi : r i j) : 2 * w i ≤ ∑ t, w t := by
    obtain ⟨k, hk⟩ := succ
    have hjk : j ≠ k := by
      intro e
      exact hr.loopless j (by simpa only [← e] using hk)
    have hki : k ≠ i := by
      intro e
      exact hr.asymmetric hi (by simpa only [e] using hk)
    obtain ⟨s, hs, hv⟩ : ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ s * coeff r i k = 1 := by
      by_cases h : r i k
      · exact ⟨1, Or.inl rfl, by simp [coeff_arc h]⟩
      · have path : ∃ u, r i u ∧ r u k := ⟨j, hi, hk⟩
        exact ⟨-1, Or.inr rfl, by
          simp [coeff, signedNeighbor, firstNeighbors, secondNeighbors, hki, h, path]⟩
    have hn (t : V) : 0 ≤ w t * (1 + s * coeff r t k) := by
      apply mul_nonneg (hw t)
      obtain ⟨hl, hu⟩ := coeff_bounds r t k
      rcases hs with h | h <;> rw [h] <;> linarith
    have hle := Finset.single_le_sum (f := fun t => w t * (1 + s * coeff r t k))
      (s := Finset.univ) (fun t _ => hn t) (Finset.mem_univ i)
    rw [total, off k hjk, hv] at hle
    linarith
  by_cases clean : ∃ i, r i j ∧ ¬ ∃ k, r i k ∧ r k j
  · obtain ⟨i, hi, hc⟩ := clean
    linarith [single i hi, whole i hi hc]
  · have alt (i : V) (hi : r i j) : ∃ k, r i k ∧ r k j := by
      by_contra hn
      exact clean ⟨i, hi, hn⟩
    have pred : ∃ i, r i j := by
      by_contra! h
      have hn := Finset.sum_nonpos (s := (Finset.univ : Finset V))
        (fun t _ => mul_nonpos_of_nonneg_of_nonpos (hw t) (coeff_nonarc (h t)))
      linarith
    obtain ⟨a, ha⟩ := pred
    obtain ⟨b, ab, hb⟩ := alt a ha
    obtain ⟨c, bc, hc⟩ := alt b hb
    have hab : a ≠ b := by
      intro e
      exact hr.loopless b (by simpa only [e] using ab)
    have hbc : b ≠ c := by
      intro e
      exact hr.loopless c (by simpa only [e] using bc)
    have hac : a ≠ c := by
      intro e
      exact hr.asymmetric ab (by simpa only [← e] using bc)
    have le := three_le_sum (fun t => w t * (1 + 1 * coeff r t j))
      (fun t => mul_nonneg (hw t) (by linarith [(coeff_bounds r t j).1]))
      hab hac hbc
    rw [total, diag] at le
    simp only [coeff_arc ha, coeff_arc hb, coeff_arc hc] at le
    linarith [half a ha, half b hb, half c hc]

theorem counts_floor {V : Type} [Fintype V] [DecidableEq V] {r : V → V → Prop}
    (hr : IsOriented r) (B : Matrix V V ℚ) (hB : ∀ j i, 0 ≤ B j i)
    (hBM : B * (coeff r : Matrix V V ℚ) = 1)
    (half : ∀ i j, r i j → 1 ≤ 2 * B j i)
    (whole : ∀ i j, r i j → (¬ ∃ k, r i k ∧ r k j) → 1 ≤ B j i)
    (x : V → ℕ) (gap : ∀ i, 1 ≤ ∑ t, coeff r i t * (x t : ℚ)) (j : V) :
    2 ≤ x j := by
  classical
  have inv (i k : V) : (∑ t, B i t * coeff r t k) = if i = k then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun A : Matrix V V ℚ => A i k) hBM
  have succ : ∃ k, r j k := by
    by_contra! hn
    have hle := Finset.sum_nonpos (s := (Finset.univ : Finset V))
      (fun t _ => mul_nonpos_of_nonpos_of_nonneg (coeff_nonarc (hn t))
        (Nat.cast_nonneg (x t) : (0 : ℚ) ≤ x t))
    linarith [gap j]
  have floor := inverse_row_floor hr j (B j) (hB j)
    (by simpa using inv j j) (fun k hk => by simpa [hk] using inv j k)
    succ (fun i => half i j) (fun i => whole i j)
  have bound : (2 : ℚ) ≤ x j := calc
    2 ≤ ∑ i, B j i := floor
    _ ≤ ∑ i, B j i * ∑ t, coeff r i t * (x t : ℚ) :=
      Finset.sum_le_sum fun i _ => by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (gap i) (hB j i)
    _ = (x j : ℚ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, inv]
      simp [ite_mul]
  exact_mod_cast bound

end CloneFloor
```
