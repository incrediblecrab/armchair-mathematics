```lean
-- v counts surviving vertices, z counts twice the surviving edges, and
-- t counts retained members of the original maximum independent set.
theorem thinning_joint_certificate {ι : Type*} (I : Finset ι)
    (w v t z : ι → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : ∀ i ∈ I, 0 < w i)
    (ht : ∀ i ∈ I, 0 ≤ t i) (hz : ∀ i ∈ I, 0 ≤ z i)
    (hV : 0 < ∑ i ∈ I, w i * v i)
    (hbudget :
      a * (∑ i ∈ I, w i * t i) + b * (∑ i ∈ I, w i * z i) ≤
        ∑ i ∈ I, w i * v i) :
    ∃ i ∈ I, 0 < v i ∧ a * t i ≤ v i ∧ b * z i ≤ v i ∧
      4 * a * b * t i * z i ≤ (v i)^2 := by
  classical
  have hmass : (∑ i ∈ I, w i * (a * t i + b * z i)) ≤
      ∑ i ∈ I, w i * v i := by
    calc
      _ = ∑ i ∈ I, (a * (w i * t i) + b * (w i * z i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ _ := by
        simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hbudget
  have hsome : ∃ j ∈ I, 0 < v j := by
    by_contra! hn
    exact (not_lt_of_ge (Finset.sum_nonpos fun i hi =>
      mul_nonpos_of_nonneg_of_nonpos (hw i hi).le (hn i hi))) hV
  obtain ⟨j, hj, hjv⟩ := hsome
  have hwitness : ∃ i ∈ I, 0 < v i ∧ a * t i + b * z i ≤ v i := by
    by_contra! hn
    have hle (i : ι) (hi : i ∈ I) : v i ≤ a * t i + b * z i := by
      by_cases hp : 0 < v i
      · exact (hn i hi hp).le
      · exact (le_of_not_gt hp).trans
          (add_nonneg (mul_nonneg ha.le (ht i hi)) (mul_nonneg hb.le (hz i hi)))
    exact (not_lt_of_ge hmass) (Finset.sum_lt_sum
      (fun i hi => mul_le_mul_of_nonneg_left (hle i hi) (hw i hi).le)
      ⟨j, hj, mul_lt_mul_of_pos_left (hn j hj hjv) (hw j hj)⟩)
  obtain ⟨i, hi, hvi, hlin⟩ := hwitness
  have hat := mul_nonneg ha.le (ht i hi)
  have hbz := mul_nonneg hb.le (hz i hi)
  refine ⟨i, hi, hvi, by linarith, by linarith, ?_⟩
  nlinarith only [sq_nonneg (a * t i - b * z i),
    mul_nonneg (sub_nonneg.mpr hlin) (add_nonneg hvi.le (add_nonneg hat hbz))]
```
