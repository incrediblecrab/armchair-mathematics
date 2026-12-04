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
  induction hcard : A.card using Nat.strong_induction_on generalizing A M with
  | ind n ih =>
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
      rw [← hcard]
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

theorem scale_witness (v : ℕ → ℝ) (N : ℕ) (a T s : ℝ)
    (hstart : v 0 = a) (ha : a ≤ s) (hT : 2*T ≤ s)
    (hstep : ∀ i < N, v (i+1) ≤ v i + a) (hend : T ≤ v N) :
    ∃ i ≤ N, T ≤ v i ∧ v i ≤ s := by
  by_cases h : T ≤ a
  · exact ⟨0, Nat.zero_le _, hstart.symm ▸ h, hstart.symm ▸ ha⟩
  induction N with
  | zero => exact ⟨0, le_rfl, hend, hstart.trans_le ha⟩
  | succ N ih =>
    by_cases hp : T ≤ v N
    · obtain ⟨i, hi, hl, hu⟩ := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj)) hp
      exact ⟨i, hi.trans (Nat.le_succ _), hl, hu⟩
    · exact ⟨N+1, le_rfl, hend, by linarith [hstep N (Nat.lt_succ_self N)]⟩

theorem axis_multiplicity {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    {ι : Type*} (I : Finset ι) (o : S) (p : ι → S) (s D : ℝ)
    (hs : 0 < s) (hD : 0 < D) (n : ℕ) (hn : 8*D < (2 : ℝ)^n)
    (haxis : ∀ i ∈ I, s/(4*D) ≤ dist (p i) o ∧ dist (p i) o ≤ s)
    (hmixed : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → dist (p i) o ≤ dist (p i) (p j)) :
    I.card ≤ b^n := by
  apply prism_pack_labels hb p (s/(8*D)) (by positivity) n o I
  · intro i hi
    apply (haxis i hi).2.trans_lt
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_right hn hs]
  · intro i hi j hj hij
    have e : 2*(s/(8*D)) = s/(4*D) := by
      field_simp
      <;> ring
    exact e.le.trans ((haxis i hi).1.trans (hmixed i hi j hj hij))

end ProductFold
```
