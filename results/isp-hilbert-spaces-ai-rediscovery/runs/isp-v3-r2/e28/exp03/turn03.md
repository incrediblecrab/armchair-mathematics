```lean
open Filter Topology

theorem ternary_normalization_estimates
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (W : H →L[ℂ] H) (c : ℕ → ℂ)
    (hc : ∀ m, ‖c m‖ = ‖W ^ ((3 : ℕ) ^ m)‖)
    (hnz : ∀ m : ℕ, ‖W ^ ((3 : ℕ) ^ m)‖ ≠ 0)
    (hr : ∀ m : ℕ, ‖W ^ ((3 : ℕ) ^ (m+1))‖ / ‖W ^ ((3 : ℕ) ^ m)‖ ^ 3 =
      ((2 : ℝ) ^ (2 * (3 : ℕ)^m))⁻¹) :
    let X := fun m : ℕ => (c m)⁻¹ • W ^ ((3 : ℕ)^m)
    let S := fun m : ℕ => (-3 : ℂ) • (X m)^2
    (∀ m, ‖S m‖ ≤ 3) ∧
    (∀ m, ‖(S m)^3‖ ≤ 27 * (((2 : ℝ) ^ (2 * (3 : ℕ)^m))⁻¹)^2) ∧
    Tendsto (fun m => ‖(S m)^3‖) atTop (𝓝 0) ∧
    ∀ B : H →L[ℂ] H, Commute B W → ∀ m, Commute B (S m) := by
  let X := fun m : ℕ => (c m)⁻¹ • W ^ ((3 : ℕ)^m)
  let S := fun m : ℕ => (-3 : ℂ) • (X m)^2
  have hx (m : ℕ) : ‖X m‖ = 1 := by
    change ‖(c m)⁻¹ • W ^ ((3 : ℕ)^m)‖ = 1
    rw [norm_smul, norm_inv, hc, inv_mul_cancel₀ (hnz m)]
  have hx3 (m : ℕ) : ‖(X m)^3‖ = ((2 : ℝ) ^ (2 * (3 : ℕ)^m))⁻¹ := by
    calc
      _ = (‖W ^ ((3 : ℕ)^m)‖⁻¹)^3 * ‖W ^ ((3 : ℕ)^(m+1))‖ := by
        change ‖((c m)⁻¹ • W ^ ((3 : ℕ)^m))^3‖ = _
        rw [smul_pow, norm_smul, norm_pow, norm_inv, hc, ← pow_mul, pow_succ (3 : ℕ) m]
      _ = _ := by simpa only [div_eq_mul_inv, inv_pow, mul_comm] using hr m
  have hb (m : ℕ) : ‖S m‖ ≤ 3 := by
    have hh := norm_pow_le (X m) 2
    rw [hx, one_pow] at hh
    calc
      ‖S m‖ = 3 * ‖(X m)^2‖ := by norm_num [S, norm_smul]
      _ ≤ 3 := by linarith
  have hdec (m : ℕ) : ‖(S m)^3‖ ≤ 27 * (((2 : ℝ) ^ (2 * (3 : ℕ)^m))⁻¹)^2 := by
    have he : ((X m)^2)^3 = ((X m)^3)^2 := by simp only [← pow_mul] <;> rfl
    calc
      ‖(S m)^3‖ = 27 * ‖((X m)^3)^2‖ := by
        norm_num [S, smul_pow, norm_smul, norm_pow, he]
      _ ≤ 27 * ‖(X m)^3‖^2 :=
        mul_le_mul_of_nonneg_left (norm_pow_le _ _) (by norm_num)
      _ = _ := by rw [hx3]
  have hg (m : ℕ) : m ≤ 2 * (3 : ℕ)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      have hpos : 0 < (3 : ℕ)^m := by positivity
      omega
  have ht : Tendsto (fun m : ℕ => ((2 : ℝ) ^ (2 * (3 : ℕ)^m))⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).comp (tendsto_atTop_mono hg tendsto_id)
  refine ⟨hb, hdec, squeeze_zero (fun m => norm_nonneg ((S m)^3)) hdec ?_, ?_⟩
  · simpa using (ht.pow 2).const_mul 27
  · intro B hB m
    have hscale (t : ℂ) (A : H →L[ℂ] H) (hA : Commute B A) : Commute B (t • A) := by
      change B * (t • A) = (t • A) * B
      rw [mul_smul_comm, smul_mul_assoc, hA.eq]
    exact hscale _ _ ((hscale _ _ (hB.pow_right ((3 : ℕ)^m))).pow_right 2)
```
