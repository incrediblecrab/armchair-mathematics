```lean
namespace BandMoment

noncomputable section

def cell (X : ℝ) (n : ℕ) : Set ℝ :=
  Set.Ico (Real.log (n : ℝ)) (Real.log (n : ℝ) + 1 / X)

theorem log_cell_gap {m n : ℕ} {X : ℝ} (hm : 0 < m) (hmn : m < n)
    (hnX : (n : ℝ) ≤ X) :
    Real.log (m : ℝ) + 1 / X ≤ Real.log (n : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hm.trans hmn
  have hstep : (m : ℝ) + 1 ≤ n := by
    exact_mod_cast (show m + 1 ≤ n by omega)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hm' hn')
  rw [Real.log_div hm'.ne' hn'.ne'] at hlog
  have hquot : (m : ℝ) / n ≤ 1 - 1 / (n : ℝ) := calc
    (m : ℝ) / n ≤ ((n : ℝ) - 1) / n :=
      div_le_div_of_nonneg_right (by linarith) hn'.le
    _ = 1 - 1 / (n : ℝ) := by rw [sub_div, div_self hn'.ne']
  have hwidth : 1 / X ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn' hnX
  linarith

theorem cells_disjoint {m n : ℕ} {X : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hmX : (m : ℝ) ≤ X) (hnX : (n : ℝ) ≤ X)
    (hne : m ≠ n) : Disjoint (cell X m) (cell X n) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hne with h | h
  · exact (not_lt_of_ge ((log_cell_gap hm h hnX).trans hy.1)) hx.2
  · exact (not_lt_of_ge ((log_cell_gap hn h hmX).trans hx.1)) hy.2

theorem pointwise_diagonal {X : ℝ} (s : Finset ℕ)
    (hs : ∀ n ∈ s, 0 < n ∧ (n : ℝ) ≤ X) (a : ℕ → ℂ) (x : ℝ) :
    ‖∑ n ∈ s, (cell X n).indicator (fun _ => a n) x‖ ^ 2 =
      ∑ n ∈ s, (cell X n).indicator (fun _ => ‖a n‖ ^ 2) x := by
  classical
  by_cases hex : ∃ n ∈ s, x ∈ cell X n
  · obtain ⟨n, hn, hxn⟩ := hex
    have hsingle {M : Type} [AddCommMonoid M] (b : ℕ → M) :
        (∑ k ∈ s, (cell X k).indicator (fun _ => b k) x) = b n := by
      rw [Finset.sum_eq_single n]
      · simp [Set.indicator, hxn]
      · intro k hk hkn
        have hd := cells_disjoint (hs k hk).1 (hs n hn).1 (hs k hk).2 (hs n hn).2 hkn
        have hout : x ∉ cell X k := fun hxk => Set.disjoint_left.mp hd hxk hxn
        simp [Set.indicator, hout]
      · exact fun h => (h hn).elim
    rw [hsingle a, hsingle (fun k => ‖a k‖ ^ 2)]
  · have hzero {M : Type} [AddCommMonoid M] (b : ℕ → M) :
        (∑ k ∈ s, (cell X k).indicator (fun _ => b k) x) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hout : x ∉ cell X k := fun hxk => hex ⟨k, hk, hxk⟩
      simp [Set.indicator, hout]
    rw [hzero a, hzero (fun k => ‖a k‖ ^ 2)]
    simp

end

end BandMoment

#check MeasureTheory.integrableOn_const
#check MeasureTheory.integrable_indicator_iff
#check MeasureTheory.integral_indicator
#check MeasureTheory.setIntegral_const
#check Real.volume_Ico
```
