```lean
namespace SlackDual
open scoped BigOperators RealInnerProductSpace
noncomputable section

private theorem right_slope {g q : ℝ} (hq : 0 ≤ q)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ t * (g + t*q)) : 0 ≤ g := by
  by_contra! hg
  let t := min 1 ((-g/2)/(q+1))
  have ht : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have H := h t ht (min_le_left ..)
  have K := (le_div_iff₀ (show 0 < q+1 by linarith)).mp
    (show t ≤ (-g/2)/(q+1) from min_le_right ..)
  exact (not_lt_of_ge H) (mul_neg_of_pos_of_neg ht (by nlinarith only [K, ht, hg]))

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem weighted_slack (b : ι → E) (r w : ι → ℝ) (hw : ∑ j, w j = 1) (z : E) :
    (∑ j, w j * (r j - ‖b j - z‖^2)) =
      (∑ j, w j * (r j - ‖b j‖^2)) + ‖∑ j, w j • b j‖^2 -
      ‖(∑ j, w j • b j) - z‖^2 := by
  classical
  have hi : ⟪∑ j, w j • b j, z⟫ = ∑ j, w j * ⟪b j, z⟫ := by
    simp [sum_inner, real_inner_smul_left]
  calc
    _ = ∑ j, (w j * (r j - ‖b j‖^2) + 2*(w j*⟪b j, z⟫) - w j*‖z‖^2) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_sub_sq_real]
      ring
    _ = _ := by
      rw [norm_sub_sq_real, hi, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, hw, one_mul]
      ring

theorem height_budget (b : ι → E) (r w : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) (z : E) (d : ℝ)
    (hd : ∀ i, d ≤ r i - ‖b i - z‖^2) :
    d + ‖(∑ j, w j • b j) - z‖^2 ≤
      (∑ j, w j * (r j - ‖b j‖^2)) + ‖∑ j, w j • b j‖^2 := by
  have H : (∑ i, w i * d) ≤ ∑ i, w i * (r i - ‖b i - z‖^2) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd i) (hw0 i)
  rw [← Finset.sum_mul, hw, one_mul, weighted_slack b r w hw z] at H
  linarith only [H]

theorem optimal_weights [Nonempty ι] (b : ι → E) (r : ι → ℝ) :
    ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      ∀ i, (∑ j, w j * (r j - ‖b j‖^2)) + ‖∑ j, w j • b j‖^2 ≤
        r i - ‖b i - ∑ j, w j • b j‖^2 := by
  classical
  let W : Set (ι → ℝ) := Set.Icc 0 1 ∩ {w | ∑ j, w j = 1}
  let m (w : ι → ℝ) := ∑ j, w j • b j
  let B (w : ι → ℝ) := ∑ j, w j * (r j - ‖b j‖^2)
  let F (w : ι → ℝ) := B w + ‖m w‖^2
  have hc : IsCompact W := by
    apply isCompact_Icc.inter_right
    exact isClosed_eq (by fun_prop) continuous_const
  have hn : W.Nonempty := by
    let i := Classical.arbitrary ι
    refine ⟨fun j => if j = i then 1 else 0, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro j
      change 0 ≤ if j = i then (1:ℝ) else 0
      split <;> norm_num
    · intro j
      change (if j = i then (1:ℝ) else 0) ≤ 1
      split <;> norm_num
    · change (∑ j : ι, if j = i then (1:ℝ) else 0) = 1
      simp
  have hf : Continuous F := by dsimp [F, B, m]; fun_prop
  obtain ⟨w, hw, hmin⟩ := hc.exists_isMinOn hn hf.continuousOn
  have sumw : ∑ j, w j = 1 := hw.2
  refine ⟨w, hw.1.1, sumw, ?_⟩
  intro i
  have hd : 0 ≤ r i - ‖b i‖^2 - B w + 2 * ⟪m w, b i - m w⟫ := by
    apply right_slope (sq_nonneg ‖b i - m w‖)
    intro t ht ht'
    let w' (j : ι) := (1-t)*w j + if j=i then t else 0
    have mem : w' ∈ W := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro j
        have h0 := mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ w j from hw.1.1 j)
        change 0 ≤ (1-t)*w j + (if j=i then t else 0)
        split <;> linarith
      · intro j
        have h1 := mul_le_mul_of_nonneg_left (show w j ≤ 1 from hw.1.2 j)
          (sub_nonneg.mpr ht')
        change (1-t)*w j + (if j=i then t else 0) ≤ (1:ℝ)
        split <;> linarith only [h1, ht]
      · change ∑ j, w' j = 1
        simp [w', Finset.sum_add_distrib, ← Finset.mul_sum, sumw]
    have hm : m w' = m w + t • (b i - m w) := calc
      m w' = ∑ j, ((1-t) • (w j • b j) + if j=i then t • b j else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j=i <;> simp [w', hj, add_smul, mul_smul]
      _ = (1-t) • m w + t • b i := by
        simp [m, Finset.sum_add_distrib, Finset.smul_sum]
      _ = m w + t • (b i - m w) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
    have hB : B w' = (1-t)*B w + t*(r i - ‖b i‖^2) := calc
      B w' = ∑ j, ((1-t)*(w j*(r j - ‖b j‖^2)) +
          if j=i then t*(r j - ‖b j‖^2) else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j=i <;> simp [w', hj, add_mul, mul_assoc]
      _ = _ := by simp [B, Finset.sum_add_distrib, Finset.mul_sum]
    have H : F w ≤ F w' := by
      first | exact hmin mem | exact hmin w' mem | exact (isMinOn_iff.mp hmin) w' mem
    change B w + ‖m w‖^2 ≤ B w' + ‖m w'‖^2 at H
    rw [hB, hm, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.le] at H
    nlinarith only [H]
  change B w + ‖m w‖^2 ≤ r i - ‖b i - m w‖^2
  rw [norm_sub_sq_real, ← sub_nonneg]
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hd
  linarith only [hd, real_inner_comm (m w) (b i)]

theorem center_certificate [Nonempty ι] (b : ι → E) (r : ι → ℝ) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      let m := ∑ i, w i • b i
      let H := (∑ i, w i * (r i - ‖b i‖^2)) + ‖m‖^2
      (∀ i, H ≤ r i - ‖b i - m‖^2) ∧
      (∀ (z : E) (d : ℝ), (∀ i, d ≤ r i - ‖b i - z‖^2) →
        d + ‖m-z‖^2 ≤ H) ∧
      ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) → (∑ i, v i) = 1 →
        H ≤ (∑ i, v i * (r i - ‖b i‖^2)) + ‖∑ i, v i • b i‖^2 := by
  obtain ⟨w, hw0, hw, hopt⟩ := optimal_weights b r
  refine ⟨w, hw0, hw, hopt, ?_, ?_⟩
  · intro z d hd
    exact height_budget b r w hw0 hw z d hd
  · intro v hv0 hv
    have H := height_budget b r v hv0 hv (∑ i, w i • b i) _ hopt
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) H

def variance (a : ι → E) (w : ι → ℝ) : ℝ :=
  (∑ i, w i * ‖a i‖^2) - ‖∑ i, w i • a i‖^2

theorem variance_split (a : ι → E) (w : ι → ℝ) (hw : ∑ i, w i = 1) (x : E) :
    (∑ i, w i * ‖a i - x‖^2) = variance a w + ‖(∑ i, w i • a i) - x‖^2 := by
  have H := weighted_slack a (fun _ => 0) w hw x
  simp only [zero_sub, mul_neg, Finset.sum_neg_distrib] at H
  unfold variance
  linarith only [H]

theorem pair_variance (a : ι → E) (w : ι → ℝ) (hw : ∑ i, w i = 1) :
    (∑ i, w i * (∑ j, w j * ‖a j - a i‖^2)) = 2 * variance a w := by
  let m := ∑ i, w i • a i
  calc
    _ = ∑ i, w i * (variance a w + ‖a i - m‖^2) := by
      apply Finset.sum_congr rfl
      intro i _
      have H := variance_split a w hw (a i)
      change _ = variance a w + ‖m - a i‖^2 at H
      rw [norm_sub_rev m (a i)] at H
      rw [H]
    _ = (∑ i, w i) * variance a w + (∑ i, w i * ‖a i - m‖^2) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ = _ := by
      have H := variance_split a w hw m
      change _ = variance a w + ‖m - m‖^2 at H
      rw [hw, H]
      simp <;> ring

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem variance_contraction (a : ι → X) (b : ι → E) (w : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hc : ∀ i j, ‖b i - b j‖ ≤ ‖a i - a j‖) : variance b w ≤ variance a w := by
  have H : (∑ i, w i * (∑ j, w j * ‖b j - b i‖^2)) ≤
      ∑ i, w i * (∑ j, w j * ‖a j - a i‖^2) := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw0 i)
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hc j i) 2) (hw0 j)
  rw [pair_variance b w hw, pair_variance a w hw] at H
  linarith only [H]

theorem source_value (a : ι → X) (b : ι → E) (w : ι → ℝ) (hw : ∑ i, w i = 1) (x : X) :
    (∑ i, w i * (‖a i - x‖^2 - ‖b i‖^2)) + ‖∑ i, w i • b i‖^2 =
      ‖(∑ i, w i • a i) - x‖^2 + variance a w - variance b w := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [variance_split a w hw x]
  unfold variance
  ring

end
end SlackDual
```
