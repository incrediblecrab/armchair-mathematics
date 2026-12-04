```lean
namespace ProductFold

theorem lacunary_sum {ι E : Type*} [NormedAddCommGroup E]
    (v : ι → E) (A : Finset ι) (M : ℝ) (hM : 0 ≤ M)
    (bound : ∀ i ∈ A, ‖v i‖ ≤ M)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      4 * ‖v i‖ ≤ ‖v j‖ ∨ 4 * ‖v j‖ ≤ ‖v i‖) :
    ‖∑ i ∈ A, v i‖ ≤ (4/3 : ℝ) * M ∧
    (∑ i ∈ A, ‖v i‖^2) ≤ (16/15 : ℝ) * M^2 ∧
    (5/12 : ℝ) * (∑ i ∈ A, ‖v i‖^2) ≤ ‖∑ i ∈ A, v i‖^2 ∧
    ‖∑ i ∈ A, v i‖^2 ≤ (5/3 : ℝ) * (∑ i ∈ A, ‖v i‖^2) := by
  classical
  induction n : A.card using Nat.strong_induction_on generalizing A M with
  | h n ih =>
    by_cases h0 : A = ∅
    · simp [h0] <;> positivity
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image A (fun j => ‖v j‖)
      (Finset.nonempty_iff_ne_empty.mpr h0)
    let B := A.erase i
    have memB {j} (hj : j ∈ B) : j ≠ i ∧ j ∈ A := Finset.mem_erase.mp hj
    have tail (j) (hj : j ∈ B) : ‖v j‖ ≤ ‖v i‖ / 4 := by
      obtain ⟨hne, hj'⟩ := memB hj
      rcases sep j hj' i hi hne with hh | hh
      · linarith
      · linarith [hmax j hj', norm_nonneg (v j)]
    have cardlt : B.card < n := by
      rw [← n]
      exact Finset.card_lt_card (Finset.erase_ssubset hi)
    obtain ⟨hnorm, hsq, _, hup⟩ := ih B.card cardlt B (‖v i‖ / 4)
      (by positivity) tail
      (fun j hj k hk => sep j (memB hj).2 k (memB hk).2) rfl
    let w := ∑ j ∈ B, v j
    let Q := ∑ j ∈ B, ‖v j‖^2
    change ‖w‖ ≤ _ at hnorm
    change Q ≤ _ at hsq
    change ‖w‖^2 ≤ (5/3 : ℝ)*Q at hup
    have he : (∑ j ∈ A, v j) = w + v i := (Finset.sum_erase_add _ _ hi).symm
    have he' : (∑ j ∈ A, ‖v j‖^2) = Q + ‖v i‖^2 := (Finset.sum_erase_add _ _ hi).symm
    rw [he, he']
    have U := norm_add_le w (v i)
    have T : ‖v i‖ ≤ ‖w + v i‖ + ‖w‖ := by
      simpa using norm_sub_le (w + v i) w
    have L := pow_le_pow_left₀ (by positivity : 0 ≤ (2/3 : ℝ)*‖v i‖)
      (show (2/3 : ℝ)*‖v i‖ ≤ ‖w + v i‖ by linarith) 2
    have U2 := pow_le_pow_left₀ (norm_nonneg _) U 2
    have cross := mul_le_mul_of_nonneg_right
      (show ‖w‖ ≤ ‖v i‖/3 by linarith) (norm_nonneg (v i))
    have Msq := pow_le_pow_left₀ (norm_nonneg _) (bound i hi) 2
    exact ⟨by linarith [bound i hi], by nlinarith only [hsq, Msq],
      by nlinarith only [hsq, L], by nlinarith only [U2, hup, cross]⟩

end ProductFold
```
