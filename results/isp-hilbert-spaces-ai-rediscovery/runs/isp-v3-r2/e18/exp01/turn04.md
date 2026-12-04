```lean
open Filter Topology
open scoped BigOperators

private theorem gram_pairing_norm_self
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : H) :
    ‖inner ℂ v v‖ = ‖v‖ ^ 2 := by
  simp [inner_self_eq_norm_sq_to_K]

private theorem gram_dual_norm_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S D : H →L[ℂ] H) (honto : Function.Surjective S)
    (hpair : ∀ a z : H, inner ℂ (S a) (D z) = inner ℂ a z)
    (x : H) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ a : H, ‖inner ℂ a x‖ ≤ ‖S a‖ * r) : ‖D x‖ ≤ r := by
  obtain ⟨a, ha⟩ := honto (D x)
  have hb := h a
  rw [← hpair a x, ha, gram_pairing_norm_self] at hb
  by_cases hz : D x = 0
  · simpa [hz] using hr
  by_contra! hlt
  nlinarith [mul_pos (sub_pos.mpr hlt) (norm_pos_iff.mpr hz)]

/-- For `S = (I + t G)^(1/2)` and `D = S⁻¹`, the Gram form identity
implies both contractions in the kernel criterion and a bound on each column. -/
theorem gram_resolvent_factor_estimates
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T S D : H →L[ℂ] H) (v : ℕ → H) (t : ℝ) (ht : 0 ≤ t)
    (hT : ∀ z : H, ‖T.adjoint z‖ ≤ ‖z‖)
    (hv : ∀ k, T (v k) = v (k + 1))
    (honto : Function.Surjective S)
    (hpair : ∀ a z : H, inner ℂ (S a) (D z) = inner ℂ a z)
    (hsum : ∀ z : H, Summable (fun k => ‖inner ℂ z (v k)‖ ^ 2))
    (hS : ∀ z : H, ‖S z‖ ^ 2 = ‖z‖ ^ 2 + t * ∑' k, ‖inner ℂ z (v k)‖ ^ 2) :
    (∀ z : H, ‖D z‖ ≤ ‖z‖) ∧ (∀ z : H, ‖D (T z)‖ ≤ ‖D z‖) ∧
      ∀ k, t * ‖D (v k)‖ ^ 2 ≤ 1 := by
  let g (z : H) (k : ℕ) := ‖inner ℂ z (v k)‖ ^ 2
  have hg (z : H) (k : ℕ) : 0 ≤ g z k := sq_nonneg _
  have hs (z : H) : Summable (g z) := hsum z
  have hform (z : H) : ‖S z‖ ^ 2 = ‖z‖ ^ 2 + t * ∑' k, g z k := hS z
  have hlarge (z : H) : ‖z‖ ≤ ‖S z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hform]
    exact le_add_of_nonneg_right (mul_nonneg ht (tsum_nonneg (hg z)))
  have hshift (z : H) (k : ℕ) : g (T.adjoint z) k = g z (k + 1) := by
    dsimp only [g]
    rw [ContinuousLinearMap.adjoint_inner_left, hv]
  have hstep (z : H) : ‖S (T.adjoint z)‖ ≤ ‖S z‖ := by
    have split : g z 0 + ∑' k, g z (k + 1) = ∑' k, g z k := by
      simpa using (hs z).sum_add_tsum_nat_add 1
    have htail : (∑' k, g z (k + 1)) ≤ ∑' k, g z k := by
      linarith [hg z 0]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hform, hform]
    simp_rw [hshift]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hT z) 2)
      (mul_le_mul_of_nonneg_left htail ht)
  refine ⟨?_, ?_, ?_⟩
  · intro z
    apply gram_dual_norm_bound S D honto hpair z ‖z‖ (norm_nonneg _)
    intro a
    exact (norm_inner_le_norm a z).trans
      (mul_le_mul_of_nonneg_right (hlarge a) (norm_nonneg _))
  · intro z
    apply gram_dual_norm_bound S D honto hpair (T z) ‖D z‖ (norm_nonneg _)
    intro a
    rw [← ContinuousLinearMap.adjoint_inner_left T z a, ← hpair (T.adjoint a) z]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hstep a) (norm_nonneg _))
  · intro k
    obtain ⟨a, ha⟩ := honto (D (v k))
    have hcol : g a k ≤ ∑' i, g a i := by
      exact (hs a).le_tsum k (fun i _ => hg a i)
    have hb : t * g a k ≤ ‖S a‖ ^ 2 := by
      rw [hform]
      exact (mul_le_mul_of_nonneg_left hcol ht).trans
        (le_add_of_nonneg_left (sq_nonneg _))
    change t * ‖inner ℂ a (v k)‖ ^ 2 ≤ ‖S a‖ ^ 2 at hb
    rw [← hpair a (v k), ha, gram_pairing_norm_self] at hb
    by_cases hz : D (v k) = 0
    · simp [hz]
    by_contra! hlt
    have hp : 0 < ‖D (v k)‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) 2
    nlinarith [mul_pos (sub_pos.mpr hlt) hp]
```
