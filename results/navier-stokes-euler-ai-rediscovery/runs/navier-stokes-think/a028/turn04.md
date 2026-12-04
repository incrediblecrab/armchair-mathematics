```lean
open Filter
open scoped Topology BigOperators

/-- A trial linearization can have a bounded right inverse even when its
global defect is large. It suffices that on each time slab the defect costs
at most `1/4` on the current prefix and `C` on the preceding prefix.
The correction is proportional to the defect on the specific input. -/
theorem trial_right_inverse_of_slab_bounds
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [Nontrivial Y]
    (L : X →L[ℝ] Y) (T : Y →L[ℝ] X) (D : Y →L[ℝ] Y)
    (hLT : ∀ y, L (T y) = y - D y)
    (N : ℕ) (p : ℕ → Y → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ j ≤ N, ∀ y, p j y ≤ ‖y‖)
    (hend : ∀ y, ‖y‖ ≤ p N y)
    (hz : ∀ y, p 0 (D y) ≤ p 0 y / 4)
    (hs : ∀ j < N, ∀ y, p (j + 1) (D y) ≤ p (j + 1) y / 4 + C * p j y) :
    ∃ S : Y →L[ℝ] X, (∀ y, L (S y) = y) ∧
      ∀ y, ‖S y - T y‖ ≤ 2 * ‖T‖ * (max 1 (4 * C)) ^ N * ‖D y‖ := by
  let A : ℝ := max 1 (4 * C)
  have hA : 1 ≤ A := le_max_left _ _
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hCA : 4 * C ≤ A := le_max_right _ _
  have hAp (j : ℕ) : 1 ≤ A ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      simpa only [one_mul] using
        mul_le_mul ih hA (by norm_num : (0 : ℝ) ≤ 1) (pow_nonneg hA₀ j)
  have hp (n : ℕ) : ∀ j ≤ N, ∀ y : Y,
      p j ((D ^ n) y) ≤ A ^ j * ((1 / 2 : ℝ) ^ n * ‖y‖) := by
    induction n with
    | zero =>
      intro j hj y
      simp only [pow_zero, one_mul]
      change p j y ≤ A ^ j * ‖y‖
      exact (hle j hj y).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hAp j) (norm_nonneg y))
    | succ n ih =>
      intro j hj y
      rw [pow_succ' D n]
      change p j (D ((D ^ n) y)) ≤ _
      let b : ℝ := (1 / 2 : ℝ) ^ n * ‖y‖
      have hb : 0 ≤ b := by dsimp [b]; positivity
      have hnext : (1 / 2 : ℝ) ^ (n + 1) * ‖y‖ = b / 2 := by
        dsimp only [b]
        rw [pow_succ]
        ring
      rw [hnext]
      cases j with
      | zero =>
        have hi : p 0 ((D ^ n) y) ≤ A ^ 0 * b := ih 0 hj y
        simp only [pow_zero, one_mul] at hi ⊢
        linarith only [hz ((D ^ n) y), hi, hb]
      | succ j =>
        have hj' : j < N := by omega
        have hi : p (j + 1) ((D ^ n) y) ≤ A ^ (j + 1) * b := ih (j + 1) hj y
        have hlo : p j ((D ^ n) y) ≤ A ^ j * b := ih j hj'.le y
        have hc₁ := mul_le_mul_of_nonneg_left hlo hC
        have hc₂ := mul_le_mul_of_nonneg_right hCA (mul_nonneg (pow_nonneg hA₀ j) hb)
        rw [pow_succ A j] at hi ⊢
        nlinarith only [hs j hj' ((D ^ n) y), hi, hc₁, hc₂]
  have hop (n : ℕ) : ‖D ^ n‖ ≤ A ^ N * (1 / 2 : ℝ) ^ n := by
    apply (D ^ n).opNorm_le_bound (by positivity)
    intro y
    simpa only [mul_assoc] using (hend ((D ^ n) y)).trans (hp n N le_rfl y)
  have hgeo : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) using 1 <;> norm_num
  have hg : HasSum (fun n : ℕ => A ^ N * (1 / 2 : ℝ) ^ n) (A ^ N * 2) :=
    hgeo.mul_left _
  have hsum : Summable (fun n : ℕ => D ^ n) :=
    Summable.of_norm_bounded _ hg.summable hop
  let G (m : ℕ) : Y →L[ℝ] Y := ∑ k ∈ Finset.range m, D ^ k
  let Q : Y →L[ℝ] Y := ∑' n : ℕ, D ^ n
  have hq : Tendsto G atTop (𝓝 Q) := hsum.hasSum.tendsto_sum_nat
  have hQnorm : ‖Q‖ ≤ A ^ N * 2 := by
    apply le_of_tendsto_of_tendsto hq.norm hg.tendsto_sum_nat
    refine Eventually.of_forall fun m => ?_
    change ‖∑ k ∈ Finset.range m, D ^ k‖ ≤
      ∑ k ∈ Finset.range m, A ^ N * (1 / 2 : ℝ) ^ k
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hop k)
  have htel (m : ℕ) : ((1 : Y →L[ℝ] Y) - D) * G m = 1 - D ^ m := by
    induction m with
    | zero => simp [G]
    | succ m ih =>
      have hG : G (m + 1) = G m + D ^ m := Finset.sum_range_succ _ _
      rw [hG, mul_add, ih, sub_mul, one_mul, pow_succ' D m]
      abel
  have hDQ : ((1 : Y →L[ℝ] Y) - D) * Q = 1 := by
    have hc : Tendsto (fun _ : ℕ => (1 : Y →L[ℝ] Y)) atTop (𝓝 1) := tendsto_const_nhds
    have hlim : Tendsto (fun m : ℕ => (1 : Y →L[ℝ] Y) - D ^ m) atTop (𝓝 1) := by
      simpa only [sub_zero] using hc.sub hsum.tendsto_atTop_zero
    have ht : Tendsto (fun m => ((1 : Y →L[ℝ] Y) - D) * G m) atTop
        (𝓝 (((1 : Y →L[ℝ] Y) - D) * Q)) := tendsto_const_nhds.mul hq
    exact tendsto_nhds_unique ht (by simpa only [htel] using hlim)
  have hid (y : Y) : Q y - D (Q y) = y := DFunLike.congr_fun hDQ y
  refine ⟨T + T.comp (Q.comp D), ?_, ?_⟩
  · intro y
    change L (T y + T (Q (D y))) = y
    rw [map_add, hLT y, hLT (Q (D y)), hid (D y)]
    abel
  · intro y
    change ‖T y + T (Q (D y)) - T y‖ ≤ 2 * ‖T‖ * A ^ N * ‖D y‖
    rw [show T y + T (Q (D y)) - T y = T (Q (D y)) by abel]
    calc
      _ ≤ ‖T‖ * ‖Q (D y)‖ := T.le_opNorm _
      _ ≤ ‖T‖ * ((A ^ N * 2) * ‖D y‖) :=
        mul_le_mul_of_nonneg_left
          ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_right hQnorm (norm_nonneg _)))
          (norm_nonneg T)
      _ = _ := by ring
```
