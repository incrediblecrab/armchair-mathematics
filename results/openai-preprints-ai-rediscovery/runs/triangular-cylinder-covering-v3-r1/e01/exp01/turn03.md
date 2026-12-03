```lean
theorem rectCap_integral_bound (m c d L : ℝ) (hm : 0 ≤ m) (hmc : m ≤ c)
    (hd : 0 < d) (hL : 0 ≤ L) :
    (∫ x in (0 : ℝ)..L, max 0 (min m (c-d*x))) ≤ m*(2*c-m)/(2*d) := by
  let f : ℝ → ℝ := fun x => max 0 (min m (c-d*x))
  let A := (c-m)/d
  let B := c/d
  let T := max L B
  have ha : 0 ≤ A := div_nonneg (sub_nonneg.mpr hmc) hd.le
  have hab : A ≤ B :=
    (div_le_div_iff_of_pos_right hd).2 (by linarith)
  have hbt : B ≤ T := le_max_right .. 
  have hda : d*A = c-m := by dsimp [A]; field_simp [hd.ne'] <;> ring
  have hdb : d*B = c := by dsimp [B]; field_simp [hd.ne'] <;> ring
  have hf : Continuous f := by dsimp [f]; fun_prop
  have i₀ : (∫ x in (0 : ℝ)..A, f x) = A*m := by
    calc
      _ = ∫ _x in (0 : ℝ)..A, m := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le ha] at hx
        have := mul_le_mul_of_nonneg_left hx.2 hd.le
        change max 0 (min m (c-d*x)) = m
        rw [min_eq_left (by linarith : m ≤ c-d*x), max_eq_right hm]
      _ = _ := by simp [intervalIntegral.integral_const, smul_eq_mul]
  have i₁ : (∫ x in A..B, f x) = (B-A)*c - d*((B^2-A^2)/2) := by
    calc
      _ = ∫ x in A..B, c-d*x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hab] at hx
        have := mul_le_mul_of_nonneg_left hx.1 hd.le
        have := mul_le_mul_of_nonneg_left hx.2 hd.le
        change max 0 (min m (c-d*x)) = c-d*x
        rw [min_eq_right (by linarith : c-d*x ≤ m), max_eq_right (by linarith)]
      _ = _ := by
        rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable ..)
              ((continuous_const.mul continuous_id).intervalIntegrable ..),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
        <;> rfl
  have i₂ : (∫ x in B..T, f x) = 0 := by
    calc
      _ = ∫ _x in B..T, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hbt] at hx
        have := mul_le_mul_of_nonneg_left hx.1 hd.le
        exact max_eq_left ((min_le_right m (c-d*x)).trans (by linarith))
      _ = _ := by simp
  calc
    (∫ x in (0 : ℝ)..L, f x) ≤ ∫ x in (0 : ℝ)..T, f x :=
      intervalIntegral.integral_mono_interval le_rfl hL (le_max_left ..)
        (Filter.Eventually.of_forall (fun x => (le_max_left 0 (min m (c-d*x)))))
        (hf.intervalIntegrable ..)
    _ = ((∫ x in (0 : ℝ)..A, f x) + ∫ x in A..B, f x) + ∫ x in B..T, f x := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 A)
            (hf.intervalIntegrable A B),
          intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 B)
            (hf.intervalIntegrable B T)]
    _ = _ := by
      rw [i₀, i₁, i₂]
      dsimp [A, B]
      field_simp [hd.ne'] <;> ring
```
