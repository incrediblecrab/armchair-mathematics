```lean
open Filter Topology

-- At a ternary cut, F m restricts to the zeroth head cylinder.
-- F m ∘ T sees only the wrap edge. This test uses no powers or
-- polynomial approximations of the cylinder restriction itself.
theorem cut_wrap_weak_decoder_trace
    {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (T : H →L[ℂ] H) (F : ℕ → H →L[ℂ] V) (s : ℕ → ℝ)
    (hs : ∀ m, 0 ≤ s m)
    (hwrap : Tendsto (fun m => s m * ‖(F m).comp T‖) atTop (𝓝 0))
    (z y : H) (B : ℕ → H →L[ℂ] H) (C : ℝ)
    (hc : ∀ n, Commute T (B n)) (hb : ∀ n, ‖B n‖ ≤ C)
    (hy : ∀ v : H, Tendsto (fun n => inner ℂ v (B n (T z))) atTop
      (𝓝 (inner ℂ v y))) :
    Tendsto (fun m => s m * ‖F m y‖) atTop (𝓝 0) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  have he (n : ℕ) : B n (T z) = T (B n z) :=
    congrArg (fun A : H →L[ℂ] H => A z) (hc n).eq.symm
  have hbound (m : ℕ) : ‖F m y‖ ≤ ‖(F m).comp T‖ * (C * ‖z‖) := by
    let q := F m y
    change ‖q‖ ≤ _
    by_cases hq : q = 0
    · simpa [hq] using mul_nonneg (norm_nonneg ((F m).comp T))
        (mul_nonneg hC (norm_nonneg z))
    have ha (w : H) : inner ℂ q (F m w) = inner ℂ ((F m).adjoint q) w :=
      (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    have ht : Tendsto (fun n => inner ℂ q (F m (B n (T z)))) atTop
        (𝓝 (inner ℂ q q)) := by
      change Tendsto _ _ (𝓝 (inner ℂ q (F m y)))
      simp only [ha]
      exact hy _
    have hi : ‖inner ℂ q q‖ ≤ ‖q‖ * (‖(F m).comp T‖ * (C * ‖z‖)) := by
      apply le_of_tendsto ht.norm
      apply Eventually.of_forall
      intro n
      change ‖inner ℂ q (F m (B n (T z)))‖ ≤ _
      rw [he n]
      apply (norm_inner_le_norm _ _).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (((F m).comp T).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (((B n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _)))
        (norm_nonneg _))
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hq)).mp
    simpa [inner_self_eq_norm_sq_to_K, pow_two] using hi
  have hmajor (m : ℕ) :
      s m * ‖F m y‖ ≤ (s m * ‖(F m).comp T‖) * (C * ‖z‖) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound m) (hs m)
  exact squeeze_zero (fun m => mul_nonneg (hs m) (norm_nonneg _)) hmajor
    (by simpa using hwrap.mul_const (C * ‖z‖))
```
