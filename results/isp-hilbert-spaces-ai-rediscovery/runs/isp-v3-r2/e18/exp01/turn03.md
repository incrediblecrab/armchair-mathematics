```lean
open Filter Topology
open scoped BigOperators

theorem gram_scale_necessary_of_projection
    (p e b : ℕ → ℝ) {a : ℝ} (ha : 0 < a)
    (hp : Tendsto p atTop (𝓝 a)) (he : Tendsto e atTop (𝓝 0))
    (hne : ∀ j, 0 ≤ e j) (h : ∀ j, p j ≤ (1 + b j) * e j) :
    Tendsto b atTop atTop := by
  apply tendsto_atTop.2
  intro C
  have hsmall : Tendsto (fun j => (1 + C) * e j) atTop (𝓝 0) := by
    simpa using he.const_mul (1 + C)
  have hs : ∀ᶠ j in atTop, (1 + C) * e j < a / 2 :=
    hsmall.eventually (gt_mem_nhds (half_pos ha))
  have hl : ∀ᶠ j in atTop, a / 2 < p j :=
    hp.eventually (lt_mem_nhds (half_lt_self ha))
  filter_upwards [hs, hl] with j hj hk
  by_contra! hC
  have hb := mul_le_mul_of_nonneg_right
    (show 1 + b j ≤ 1 + C by linarith) (hne j)
  linarith [h j]

theorem gram_null_of_finite_column_approximants
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (D : ℕ → H →L[ℂ] H) (F : ℕ → ℕ → H) (u : H)
    (hD : ∀ j (z : H), ‖D j z‖ ≤ ‖z‖)
    (hF : ∀ k, Tendsto (fun j => D j (F k j)) atTop (𝓝 0))
    (hu : ∀ ε : ℝ, 0 < ε → ∃ (s : Finset ℕ) (a : ℕ → ℂ),
      ∀ᶠ j in atTop, ‖u - ∑ k ∈ s, a k • F k j‖ < ε) :
    Tendsto (fun j => D j u) atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨s, a, hs⟩ := hu (ε / 2) (half_pos hε)
  have hc (k : ℕ) : Tendsto (fun j => a k • D j (F k j)) atTop (𝓝 0) := by
    have hcst : Tendsto (fun _ : ℕ => a k) atTop (𝓝 (a k)) := tendsto_const_nhds
    simpa only [smul_zero] using hcst.smul (hF k)
  have hsum (A : Finset ℕ) :
      Tendsto (fun j => ∑ k ∈ A, a k • D j (F k j)) atTop (𝓝 0) := by
    induction A using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : H)) atTop (𝓝 0))
    | @insert k A hk ih =>
      simpa only [Finset.sum_insert hk, add_zero] using (hc k).add ih
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hsum s) (ε / 2) (half_pos hε)
  obtain ⟨N', hN'⟩ := eventually_atTop.1 hs
  refine ⟨max N N', fun j hj => ?_⟩
  have h₁ := hD j (u - ∑ k ∈ s, a k • F k j)
  simp only [map_sub, map_sum, map_smul] at h₁
  have h₂ := hN j ((le_max_left N N').trans hj)
  have h₃ := hN' j ((le_max_right N N').trans hj)
  rw [dist_zero_right] at h₂ ⊢
  have h₄ := norm_add_le
    (D j u - ∑ k ∈ s, a k • D j (F k j)) (∑ k ∈ s, a k • D j (F k j))
  rw [sub_add_cancel] at h₄
  linarith
```
