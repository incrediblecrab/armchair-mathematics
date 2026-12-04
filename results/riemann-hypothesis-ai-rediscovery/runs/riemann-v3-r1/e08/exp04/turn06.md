```lean
open MeasureTheory

noncomputable def shellPairTent (x u : ℝ) : ℝ :=
  max (min (2*u - x/2) (x-u)) 0

theorem shellPairTent_edge_kernel {m n : ℝ} (hmn : 2*m ≤ n) (x : ℝ) :
    shellPairTent x m * shellPairTent x n =
      max (4*m-x) 0 * max (x-n) 0 / 2 := by
  by_cases hx : x ≤ n
  · have hz : shellPairTent x n = 0 :=
      max_eq_right ((min_le_right _ _).trans (sub_nonpos.mpr hx))
    simp [hz, max_eq_right (sub_nonpos.mpr hx)]
  by_cases hy : 4*m ≤ x
  · have hz : shellPairTent x m = 0 :=
      max_eq_right ((min_le_left _ _).trans (by linarith))
    simp [hz, max_eq_right (sub_nonpos.mpr hy)]
  have hm : shellPairTent x m = 2*m-x/2 := by
    unfold shellPairTent
    rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  have hn : shellPairTent x n = x-n := by
    unfold shellPairTent
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  rw [hm, hn, max_eq_left (by linarith : 0 ≤ 4*m-x),
    max_eq_left (by linarith : 0 ≤ x-n)]
  ring

theorem shellPairTent_clipped_edge_mass {m n a b : ℝ}
    (hmn : 2*m ≤ n) (hna : n ≤ a) (hab : a ≤ b) (hbm : b ≤ 4*m) :
    (∫ x in a..b, shellPairTent x m * shellPairTent x n) =
      (b-a)/12 * ((4*m-a)*(2*(a-n)+(b-n)) +
                   (4*m-b)*((a-n)+2*(b-n))) := by
  let F (x : ℝ) := ((4*m-n)/4)*(x-n)^2 - (1/6)*(x-n)^3
  have hd (x : ℝ) : HasDerivAt F ((4*m-x)*(x-n)/2) x := by
    have h : HasDerivAt (fun y : ℝ => y-n) 1 x := (hasDerivAt_id x).sub_const n
    convert (((h.pow 2).const_mul ((4*m-n)/4)).sub
      ((h.pow 3).const_mul (1/6 : ℝ))) using 1 <;>
      first | rfl | (funext y; dsimp [F]; ring) | (dsimp [F]; ring)
  calc
    _ = ∫ x in a..b, (4*m-x)*(x-n)/2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      change shellPairTent x m * shellPairTent x n = (4*m-x)*(x-n)/2
      rw [shellPairTent_edge_kernel hmn,
        max_eq_left (sub_nonneg.mpr (hx.2.trans hbm)),
        max_eq_left (sub_nonneg.mpr (hna.trans hx.1))]
    _ = F b - F a := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((by fun_prop : Continuous (fun x : ℝ => (4*m-x)*(x-n)/2)).intervalIntegrable ..)
    _ = _ := by dsimp [F]; ring

theorem shellPairTent_full_edge_mass {m n : ℝ} (hmn : 2*m ≤ n) (hnm : n ≤ 4*m) :
    (∫ x in n..(4*m), shellPairTent x m * shellPairTent x n) = (4*m-n)^3/12 := by
  rw [shellPairTent_clipped_edge_mass hmn le_rfl hnm le_rfl]
  ring

theorem shellPairTent_clipped_edge_le {m n a b : ℝ}
    (hmn : 2*m ≤ n) (hna : n ≤ a) (hab : a ≤ b) (hbm : b ≤ 4*m) :
    (∫ x in a..b, shellPairTent x m * shellPairTent x n) ≤ (4*m-n)^3/12 := by
  rw [shellPairTent_clipped_edge_mass hmn hna hab hbm]
  have hleft := mul_nonneg (sq_nonneg (a-n))
    (show 0 ≤ (4*m-n)+2*(4*m-a) by linarith)
  have hright := mul_nonneg (sq_nonneg (4*m-b))
    (show 0 ≤ (4*m-n)+2*(b-n) by linarith)
  linarith only [hleft, hright]

-- Index the larger integer by n = 4*m - (k+1), counting each orientation once.
theorem shellPairTent_edge_budget (X L : ℕ) (u : ℕ → ℕ → ℝ)
    (hu : ∀ m < 2*X, ∀ k < L, |u m k| ≤ ((k : ℝ)+1)^3/12) :
    (∑ m ∈ Finset.range (2*X), ∑ k ∈ Finset.range L, |u m k|) ≤
      (X : ℝ)*(L : ℝ)^4/6 := by
  calc
    _ ≤ ∑ _m ∈ Finset.range (2*X), ∑ _k ∈ Finset.range L, (L : ℝ)^3/12 := by
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum
      intro k hk
      have hkL : (k : ℝ)+1 ≤ (L : ℝ) := by
        exact_mod_cast (show k+1 ≤ L from Finset.mem_range.mp hk)
      exact (hu m (Finset.mem_range.mp hm) k (Finset.mem_range.mp hk)).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hkL 3) (by norm_num))
    _ = _ := by simp <;> ring
```
