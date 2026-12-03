```lean
noncomputable def netGraphPoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u v n : E) (t : ℝ) : E :=
  u + t • (v - u) + ((dist v u / 2) * min t (1 - t)) • n

theorem netGraph_chord_upper {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u v n : E) (hn : ‖n‖ = 1) (t s : ℝ) :
    dist (netGraphPoint u v n t) (netGraphPoint u v n s) ≤
      (3 / 2 : ℝ) * |t - s| * dist v u := by
  have hm : |min t (1-t) - min s (1-s)| ≤ |t-s| := by
    apply abs_le.mpr
    simp only [min_def]
    split_ifs <;> constructor <;> linarith [le_abs_self (t-s), neg_le_abs (t-s)]
  have he : netGraphPoint u v n t - netGraphPoint u v n s =
      (t-s) • (v-u) + ((dist v u / 2) * (min t (1-t) - min s (1-s))) • n := by
    simp only [netGraphPoint, mul_sub, sub_smul]
    abel
  have hd : 0 ≤ dist v u / 2 := by positivity
  calc
    _ = ‖(t-s) • (v-u) + ((dist v u / 2) * (min t (1-t) - min s (1-s))) • n‖ := by
      rw [dist_eq_norm, he]
    _ ≤ _ := norm_add_le _ _
    _ = |t-s| * dist v u + (dist v u / 2) * |min t (1-t) - min s (1-s)| := by
      simp only [norm_smul, Real.norm_eq_abs, abs_mul, hn, mul_one, abs_of_nonneg hd,
        dist_eq_norm]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hm hd]

theorem netGraph_private_height {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v n x : E) (hn : ‖n‖ = 1)
    (hu : inner ℝ u n = 0) (hv : inner ℝ v n = 0) (hx : inner ℝ x n = 0)
    (t : ℝ) :
    dist v u / 2 * min t (1-t) ≤ dist (netGraphPoint u v n t) x := by
  have he : inner ℝ (netGraphPoint u v n t - x) n = dist v u / 2 * min t (1-t) := by
    simp [netGraphPoint, inner_add_left, inner_sub_left, real_inner_smul_left,
      hu, hv, hx, real_inner_self_eq_norm_sq, hn]
  calc
    _ = inner ℝ (netGraphPoint u v n t - x) n := he.symm
    _ ≤ |inner ℝ (netGraphPoint u v n t - x) n| := le_abs_self _
    _ ≤ ‖netGraphPoint u v n t - x‖ * ‖n‖ := abs_real_inner_le_norm _ _
    _ = _ := by rw [hn, mul_one, dist_eq_norm]
```
