```lean
open Filter Topology

theorem mixed_polynomial_approx_eigenvectors
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (c : ℂ) (x : ℕ → E)
    (hx : Tendsto (fun j => A (x j) - c • x j) atTop (𝓝 0)) (p : Polynomial ℂ) :
    Tendsto (fun j => (Polynomial.aeval A p) (x j) - p.eval c • x j) atTop (𝓝 0) := by
  have powers (n : ℕ) :
      Tendsto (fun j => (A ^ n) (x j) - c ^ n • x j) atTop (𝓝 0) := by
    induction n with
    | zero =>
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : E)) atTop (𝓝 0))
    | succ n ih =>
      have hsum : Tendsto (fun j => A ((A ^ n) (x j) - c ^ n • x j) +
          c ^ n • (A (x j) - c • x j)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, map_zero, smul_zero, add_zero] using
          (((A.continuous.tendsto (0 : E)).comp ih).add (hx.const_smul (c ^ n)))
      apply hsum.congr'
      filter_upwards with j
      rw [pow_succ' A n, mul_apply_eq_comp, pow_succ c n, map_sub, map_smul,
        smul_sub, smul_smul]
      abel
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hsum := hp.add hq
    rw [zero_add] at hsum
    apply hsum.congr'
    filter_upwards with j
    rw [map_add, ContinuousLinearMap.add_apply, Polynomial.eval_add, add_smul]
    abel
  | monomial n a =>
    have ht := (powers n).const_smul a
    rw [smul_zero] at ht
    apply ht.congr'
    filter_upwards with j
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, Polynomial.eval_monomial, smul_sub, smul_smul]
    <;> rfl

theorem mixed_root_of_compact_polynomial
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (c : ℂ) (x : ℕ → E) (δ : ℝ) (hδ : 0 < δ)
    (hunit : ∀ j, ‖x j‖ ≤ 1)
    (hsep : ∀ j k, j ≠ k → δ ≤ ‖x j - x k‖)
    (hx : Tendsto (fun j => A (x j) - c • x j) atTop (𝓝 0))
    (p : Polynomial ℂ) (hc : IsCompactOperator ⇑(Polynomial.aeval A p)) :
    p.eval c = 0 := by
  by_contra hn
  let B := Polynomial.aeval A p
  obtain ⟨K, hK, hBK⟩ :=
    IsCompactOperator.image_closedBall_subset_compact (f := B.toLinearMap) hc 1
  have hmem (j : ℕ) : B (x j) ∈ K :=
    hBK ⟨x j, by simpa [Metric.mem_closedBall] using hunit j, rfl⟩
  obtain ⟨y, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have herr := (mixed_polynomial_approx_eigenvectors A c x hx p).comp hφ.tendsto_atTop
  change Tendsto (fun n => B (x (φ n))) atTop (𝓝 y) at hlim
  change Tendsto (fun n => B (x (φ n)) - p.eval c • x (φ n)) atTop (𝓝 0) at herr
  have hy : Tendsto (fun n => p.eval c • x (φ n)) atTop (𝓝 y) := by
    simpa only [sub_sub_cancel, sub_zero] using hlim.sub herr
  have hpos := mul_pos (norm_pos_iff.mpr hn) hδ
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq _ hpos
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  change dist (p.eval c • x (φ N)) (p.eval c • x (φ (N + 1))) < _ at hlt
  rw [dist_eq_norm, ← smul_sub, norm_smul] at hlt
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left
    (hsep _ _ (hφ (Nat.lt_succ_self N)).ne) (norm_nonneg _))) hlt

theorem mixed_no_compact_polynomial_of_infinite_separated_values
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (L : Set ℂ) (hL : L.Infinite)
    (hval : ∀ c ∈ L, ∃ (x : ℕ → E) (δ : ℝ), 0 < δ ∧
      (∀ j, ‖x j‖ ≤ 1) ∧ (∀ j k, j ≠ k → δ ≤ ‖x j - x k‖) ∧
      Tendsto (fun j => A (x j) - c • x j) atTop (𝓝 0))
    (p : Polynomial ℂ) (hp : p ≠ 0) : ¬ IsCompactOperator ⇑(Polynomial.aeval A p) := by
  classical
  intro hc
  apply hL
  apply p.roots.toFinset.finite_toSet.subset
  intro c hcL
  obtain ⟨x, δ, hδ, hu, hs, hx⟩ := hval c hcL
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr
    (mixed_root_of_compact_polynomial A c x δ hδ hu hs hx p hc))
```
