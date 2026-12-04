```lean
open Filter Topology

-- A norm approximation suffices: the error need not be divisible by T.
-- Keeping Q^k in the estimate avoids any bound on binomial coefficients.
theorem cut_power_bound_of_commuting_approx
    {A : Type*} [NormedRing A] (R Q : A) (hc : Commute R Q)
    (q e C : ℝ) (hE : ‖R - Q‖ ≤ e)
    (hQ : ∀ k : ℕ, ‖Q ^ k‖ ≤ C * q ^ k) (n k : ℕ) :
    ‖R ^ n * Q ^ k‖ ≤ (q + e) ^ n * (C * q ^ k) := by
  induction n generalizing k with
  | zero => simpa using hQ k
  | succ n ih =>
    have hsplit : R ^ (n + 1) * Q ^ k =
        R ^ n * Q ^ (k + 1) + (R ^ n * Q ^ k) * (R - Q) := by
      calc
        R ^ (n + 1) * Q ^ k = (R ^ n * Q ^ k) * R := by
          simp only [pow_succ R, mul_assoc, (hc.pow_right k).eq]
        _ = (R ^ n * Q ^ k) * Q + (R ^ n * Q ^ k) * (R - Q) := by
          rw [mul_sub]
          abel
        _ = _ := by rw [pow_succ Q, ← mul_assoc (R ^ n) (Q ^ k) Q]
    rw [hsplit]
    calc
      _ ≤ ‖R ^ n * Q ^ (k + 1)‖ + ‖(R ^ n * Q ^ k) * (R - Q)‖ := norm_add_le _ _
      _ ≤ (q + e) ^ n * (C * q ^ (k + 1)) + ((q + e) ^ n * (C * q ^ k)) * e :=
        add_le_add (ih (k + 1)) ((norm_mul_le _ _).trans
          (mul_le_mul (ih k) hE (norm_nonneg _) ((norm_nonneg _).trans (ih k))))
      _ = _ := by rw [pow_succ q, pow_succ (q + e)]; ring

-- For v = (I + L)u and α + β ≠ 0, use R = -(β/(α+β))L.
-- This also covers norm-limits of block transfers whose coefficients
-- grow too quickly for a convergent Taylor series after division by T.
theorem cut_isolate_by_small_remainder
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (R Q : H →L[ℂ] H) (hc : Commute R Q) (hE : ‖R - Q‖ ≤ (1/4 : ℝ))
    (hQ : ∃ C : ℝ, ∀ k : ℕ, ‖Q ^ k‖ ≤ C * (1/4 : ℝ) ^ k)
    (hR : ∀ z ∈ M, R z ∈ M) (u : H) (hu : u - R u ∈ M) : u ∈ M := by
  obtain ⟨C, hC⟩ := hQ
  have hb (n : ℕ) : ‖R ^ n‖ ≤ (1/2 : ℝ) ^ n * C := by
    simpa only [pow_zero, mul_one, show (1/4 : ℝ) + 1/4 = 1/2 by norm_num] using
      cut_power_bound_of_commuting_approx R Q hc (1/4) (1/4) C hE hC n 0
  have hgeom : Tendsto (fun n : ℕ => (1/2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hnorm : Tendsto (fun n : ℕ => ‖R ^ n‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => norm_nonneg _) hb (by simpa using hgeom.mul_const C)
  have hlim : Tendsto (fun n : ℕ => (R ^ n) u) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => (R ^ n).le_opNorm u)
      (by simpa using hnorm.mul_const ‖u‖)
  have hiter (n : ℕ) : u - (R ^ n) u ∈ M := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := M.add_mem hu (hR _ ih)
      rw [map_sub, sub_add_sub_cancel] at h
      simpa only [pow_succ' R, mul_apply_eq_comp] using h
  have ht : Tendsto (fun n : ℕ => u - (R ^ n) u) atTop (𝓝 (u - 0)) :=
    tendsto_const_nhds.sub hlim
  simpa using hM.mem_of_tendsto ht (Eventually.of_forall hiter)
```
