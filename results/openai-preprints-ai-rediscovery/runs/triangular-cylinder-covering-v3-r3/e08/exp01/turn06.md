```lean
open scoped BigOperators

lemma mesh_price_of_second_moment {m : ℕ} (a d : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 < d i)
    (hm : ∑ i, a i = 1) (hq : ∑ i, a i * (d i)^2 ≤ 1/4) :
    2 ≤ ∑ i, a i / d i := by
  have ht (i : Fin m) : 3 - 4*(d i)^2 ≤ 1 / d i := by
    apply (le_div_iff₀ (hd i)).2
    nlinarith only [mul_nonneg (show 0 ≤ d i + 1 by linarith [hd i])
      (sq_nonneg (2*d i-1))]
  calc
    (2 : ℝ) ≤ 3 * (∑ i, a i) - 4 * (∑ i, a i * (d i)^2) := by
      rw [hm]
      linarith
    _ = ∑ i, a i * (3 - 4*(d i)^2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ _ := Finset.sum_le_sum (fun i _ => by
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left (ht i) (ha i))

private lemma mesh_segment_sq (U V : Space) {t C : ℝ}
    (ht₀ : -1 ≤ t) (ht₁ : t ≤ 1)
    (hp : ‖U + V‖^2 ≤ C) (hm : ‖U - V‖^2 ≤ C) :
    ‖U + t • V‖^2 + (1-t^2)*‖V‖^2 ≤ C := by
  calc
    _ = (1+t)/2 * ‖U+V‖^2 + (1-t)/2 * ‖U-V‖^2 := by
      simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      ring
    _ ≤ (1+t)/2 * C + (1-t)/2 * C :=
      add_le_add (mul_le_mul_of_nonneg_left hp (by linarith))
        (mul_le_mul_of_nonneg_left hm (by linarith))
    _ = C := by ring

lemma mesh_box_sq (U S W : Space) {p q C : ℝ}
    (hp : p ∈ Icc (-1 : ℝ) 1) (hq : q ∈ Icc (-1 : ℝ) 1)
    (hpp : ‖U+S+W‖^2 ≤ C) (hpm : ‖U+S-W‖^2 ≤ C)
    (hmp : ‖U-S+W‖^2 ≤ C) (hmm : ‖U-S-W‖^2 ≤ C) :
    ‖U+p • S+q • W‖^2 + (1-p^2)*‖S‖^2 + (1-q^2)*‖W‖^2 ≤ C := by
  have H₁ := mesh_segment_sq (U+S) W hq.1 hq.2 hpp hpm
  have H₂ := mesh_segment_sq (U-S) W hq.1 hq.2 hmp hmm
  have H₃ : ‖U+q • W+S‖^2 ≤ C-(1-q^2)*‖W‖^2 := by
    rw [add_right_comm U (q • W) S]
    linarith only [H₁]
  have H₄ : ‖U+q • W-S‖^2 ≤ C-(1-q^2)*‖W‖^2 := by
    rw [show U+q • W-S = U-S+q • W by abel]
    linarith only [H₂]
  have H := mesh_segment_sq (U+q • W) S hp.1 hp.2 H₃ H₄
  rw [add_right_comm U (q • W) (p • S)] at H
  linarith only [H]

-- The right side is a single diagonal metric, independent of the slope.
-- It preserves the two opposite-edge lengths and makes all four cross
-- edges unit length. Thus off-diagonal entries cannot improve the price
-- of any cover in this slope square, even one without any symmetry.
lemma mesh_diagonal_metric_dominates (X S W : Space) {k l : ℝ}
    (hk : k ∈ Icc (-(1/2) : ℝ) (1/2)) (hl : l ∈ Icc (-(1/2) : ℝ) (1/2))
    (hpp : ‖(2:ℝ) • X+S+W‖^2 ≤ 1) (hpm : ‖(2:ℝ) • X+S-W‖^2 ≤ 1)
    (hmp : ‖(2:ℝ) • X-S+W‖^2 ≤ 1) (hmm : ‖(2:ℝ) • X-S-W‖^2 ≤ 1) :
    ‖X+k • S+l • W‖^2 ≤
      (1-‖S‖^2-‖W‖^2)/4 + k^2*‖S‖^2 + l^2*‖W‖^2 := by
  have hp : 2*k ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hq : 2*l ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have H := mesh_box_sq ((2:ℝ) • X) S W hp hq hpp hpm hmp hmm
  have he : (2:ℝ) • X + (2*k) • S + (2*l) • W =
      (2:ℝ) • (X + k • S + l • W) := by simp only [smul_add, smul_smul]
  rw [he, norm_smul] at H
  norm_num [Real.norm_eq_abs] at H
  nlinarith only [H]
```
