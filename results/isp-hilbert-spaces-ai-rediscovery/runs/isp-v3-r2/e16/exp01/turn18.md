```lean
open Filter Topology

theorem cut_weak_decoder_power_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (x y : H) (B : ℕ → H →L[ℂ] H) (C : ℝ)
    (hc : ∀ j, Commute T (B j)) (hb : ∀ j, ‖B j‖ ≤ C)
    (hy : ∀ v : H, Tendsto (fun j => inner ℂ v (B j x)) atTop (𝓝 (inner ℂ v y)))
    (k : ℕ) : ‖(T ^ k) y‖ ≤ C * ‖(T ^ k) x‖ := by
  let q := (T ^ k) y
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  change ‖q‖ ≤ _
  by_cases hq : q = 0
  · simpa [hq] using mul_nonneg hC (norm_nonneg ((T ^ k) x))
  have ha (w : H) : inner ℂ q ((T ^ k) w) = inner ℂ ((T ^ k).adjoint q) w :=
    (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
  have ht : Tendsto (fun j => inner ℂ q ((T ^ k) (B j x))) atTop (𝓝 (inner ℂ q q)) := by
    change Tendsto _ _ (𝓝 (inner ℂ q ((T ^ k) y)))
    simp only [ha]
    exact hy _
  have hs : ‖inner ℂ q q‖ ≤ ‖q‖ * (C * ‖(T ^ k) x‖) := by
    apply le_of_tendsto ht.norm
    apply Eventually.of_forall
    intro j
    have he : (T ^ k) (B j x) = B j ((T ^ k) x) :=
      congrArg (fun L : H →L[ℂ] H => L x) ((hc j).pow_left k).eq
    change ‖inner ℂ q ((T ^ k) (B j x))‖ ≤ _
    rw [he]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((B j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb j) (norm_nonneg _)))
      (norm_nonneg _))
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hq)).mp
  simpa [inner_self_eq_norm_sq_to_K, pow_two] using hs

-- If normalized last-power probes recover |f(0)| on continuous
-- products, a difference vanishing at 0 cannot be weakly decoded
-- into either summand when its value at 0 is nonzero.
theorem cut_zero_trace_obstructs_decoder
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (x y : H) (k : ℕ → ℕ) (s : ℕ → ℝ)
    (hs : ∀ m, 0 ≤ s m) {a : ℝ} (ha : 0 < a)
    (hx : Tendsto (fun m => s m * ‖(T ^ k m) x‖) atTop (𝓝 0))
    (hy : Tendsto (fun m => s m * ‖(T ^ k m) y‖) atTop (𝓝 a)) :
    ¬ ∃ (B : ℕ → H →L[ℂ] H) (C : ℝ), (∀ j, Commute T (B j)) ∧
      (∀ j, ‖B j‖ ≤ C) ∧ ∀ v : H,
        Tendsto (fun j => inner ℂ v (B j x)) atTop (𝓝 (inner ℂ v y)) := by
  rintro ⟨B, C, hc, hb, hlim⟩
  have h0 : Tendsto (fun m => C * (s m * ‖(T ^ k m) x‖)) atTop (𝓝 0) := by
    simpa using hx.const_mul C
  apply ha.not_ge
  apply le_of_tendsto_of_tendsto hy h0
  apply Eventually.of_forall
  intro m
  calc
    _ ≤ s m * (C * ‖(T ^ k m) x‖) := mul_le_mul_of_nonneg_left
      (cut_weak_decoder_power_bound T x y B C hc hb hlim (k m)) (hs m)
    _ = _ := by ring
```
