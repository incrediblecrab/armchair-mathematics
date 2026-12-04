```lean
open Filter Topology

theorem compact_joint_pin_moments_give_invariant
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) {K : Set H} (hK : IsCompact K)
    (u v : ℕ → H) (huK : ∀ n, u n ∈ K)
    (hu : ∀ n, ‖u n‖ ≤ 1) (hv : ∀ n, ‖v n‖ ≤ 1)
    (a e : H) (ha : ‖a‖ ≤ 1) (he : ‖e‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hpin : ∀ n, δ ≤ ‖inner ℂ a (u n)‖ * ‖inner ℂ (v n) e‖)
    (hm : ∀ k : ℕ, Tendsto
      (fun n => inner ℂ (v n) (((ContinuousLinearMap.adjoint T) ^ k) (u n)))
      atTop (𝓝 0)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  let A := ContinuousLinearMap.adjoint T
  have hleft (n : ℕ) : ‖inner ℂ a (u n)‖ ≤ ‖u n‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
  have htest (n : ℕ) (w : H) : ‖inner ℂ (v n) w‖ ≤ ‖w‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hv n))
  have hupin (n : ℕ) : δ ≤ ‖u n‖ :=
    (hpin n).trans ((mul_le_of_le_one_right (norm_nonneg _) ((htest n e).trans he)).trans
      (hleft n))
  have hvpin (n : ℕ) : δ ≤ ‖inner ℂ (v n) e‖ :=
    (hpin n).trans (mul_le_of_le_one_left (norm_nonneg _) ((hleft n).trans (hu n)))
  have hpoly (p : Polynomial ℂ) : Tendsto
      (fun n => inner ℂ (v n) ((Polynomial.aeval A p) (u n))) atTop (𝓝 0) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa only [map_add, ContinuousLinearMap.add_apply, inner_add_right, add_zero]
        using hp.add hq
    | monomial k c =>
      simpa [A, ← Polynomial.C_mul_X_pow_eq_monomial, ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.algebraMap_apply, inner_smul_right] using (hm k).const_mul c
  obtain ⟨x, _, φ, hφ, hlim⟩ := hK.tendsto_subseq huK
  have hx : δ ≤ ‖x‖ := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim.norm
    (fun n => hupin (φ n))
  apply adjoint_polynomial_gap_gives_invariant T e x _ hδ
  · intro hz
    exact hδ.not_ge (by simpa [hz] using hx)
  · intro p
    let B := Polynomial.aeval A p
    have hbound (n : ℕ) : δ ≤ ‖e - B (u n)‖ + ‖inner ℂ (v n) (B (u n))‖ := calc
      δ ≤ ‖inner ℂ (v n) e‖ := hvpin n
      _ = ‖inner ℂ (v n) (e - B (u n)) + inner ℂ (v n) (B (u n))‖ := by
        rw [inner_sub_right, sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right (htest n _) _)
    have h₁ : Tendsto (fun n => ‖e - B (u (φ n))‖) atTop (𝓝 ‖e - B x‖) :=
      (tendsto_const_nhds.sub (B.continuous.continuousAt.tendsto.comp hlim)).norm
    have h₂ : Tendsto (fun n => ‖inner ℂ (v (φ n)) (B (u (φ n)))‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using ((hpoly p).comp hφ.tendsto_atTop).norm
    simpa only [add_zero] using
      le_of_tendsto_of_tendsto' tendsto_const_nhds (h₁.add h₂) (fun n => hbound (φ n))
```
