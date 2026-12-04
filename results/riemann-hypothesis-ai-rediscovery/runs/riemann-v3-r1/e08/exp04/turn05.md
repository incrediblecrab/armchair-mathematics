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
    have h := (hasDerivAt_id x).sub_const n
    convert (((h.pow 2).const_mul ((4*m-n)/4)).sub
      ((h.pow 3).const_mul (1/6 : ℝ))) using 1 <;> dsimp [F] <;> ring
  calc
    _ = ∫ x in a..b, (4*m-x)*(x-n)/2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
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
```
