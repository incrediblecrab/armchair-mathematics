```lean
namespace GaussianHeight

private theorem adjacent_log {q r : ℕ} (hr : 0 < r) (hlt : r < q) :
    1 / ((r : ℝ) + 1) ≤ Real.log ((q : ℝ) / r) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hs : (r : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hp : 0 < (r : ℝ) + 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hr' hp)
  rw [Real.log_div hr'.ne' hp.ne'] at h
  have he : (r : ℝ) / ((r : ℝ) + 1) - 1 = -(1 / ((r : ℝ) + 1)) := by
    field_simp [hp.ne'] <;> ring
  rw [he] at h
  rw [Real.log_div (hp.trans_le hs).ne' hr'.ne']
  linarith only [h, Real.log_le_log hp hs]

private theorem ordered_gap {q r : ℕ} {R : ℝ} (hr : 0 < r) (hlt : r < q)
    (hR : 0 ≤ R) (hprod : (q : ℝ) * r ≤ R^2) :
    1 / (2 * R) ≤ Real.log ((q : ℝ) / r) := by
  have h1 : 1 ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hle : (r : ℝ) ≤ q := by exact_mod_cast hlt.le
  have hs := (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg r : 0 ≤ (r : ℝ))).trans hprod
  have hrR : (r : ℝ) ≤ R := by
    by_contra! hh
    nlinarith only [hs, mul_pos (sub_pos.mpr hh) (show 0 < (r : ℝ) + R by linarith)]
  exact (one_div_le_one_div_of_le (by linarith : 0 < (r : ℝ) + 1)
    (by linarith : (r : ℝ) + 1 ≤ 2 * R)).trans (adjacent_log hr hlt)

theorem integer_frequency_gap {q r : ℕ} {R : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hne : q ≠ r) (hR : 0 ≤ R) (hprod : (q : ℝ) * r ≤ R^2) :
    1 / (2 * R) ≤ |Real.log ((q : ℝ) / r)| := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    calc
      _ ≤ Real.log ((r : ℝ) / q) := ordered_gap hq h hR (by simpa [mul_comm] using hprod)
      _ = -Real.log ((q : ℝ) / r) := by
        rw [Real.log_div hr'.ne' hq'.ne', Real.log_div hq'.ne' hr'.ne']
        ring
      _ ≤ _ := neg_le_abs _
  · exact (ordered_gap hr h hR hprod).trans (le_abs_self _)

end GaussianHeight

#check Complex.integral_boundary_rect_eq_zero_of_differentiableOn
#check intervalIntegral.norm_integral_le_integral_norm
#check Real.integral_gaussian
```
