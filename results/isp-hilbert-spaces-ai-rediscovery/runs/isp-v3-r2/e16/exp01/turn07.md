```lean
open Filter Topology

theorem cut_transfer_decay
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [Nontrivial H]
    (T C : H →L[ℂ] H) (hc : Commute T C)
    (hT : ∀ r : ℝ, 0 ≤ r →
      Tendsto (fun n : ℕ => ‖T ^ n‖ * r ^ n) atTop (𝓝 0)) (u : H) :
    Tendsto (fun n : ℕ => ((T * C) ^ n) u) atTop (𝓝 0) := by
  have hb (n : ℕ) : ‖((T * C) ^ n) u‖ ≤ (‖T ^ n‖ * ‖C‖ ^ n) * ‖u‖ := by
    calc
      _ ≤ ‖(T * C) ^ n‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [hc.mul_pow]
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (norm_nonneg _))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  exact squeeze_zero (fun n => norm_nonneg _) hb
    (by simpa using (hT ‖C‖ (norm_nonneg _)).mul_const ‖u‖)

theorem cut_strip_transfer_unit
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [Nontrivial H]
    (T C : H →L[ℂ] H) (hc : Commute T C)
    (hT : ∀ r : ℝ, 0 ≤ r →
      Tendsto (fun n : ℕ => ‖T ^ n‖ * r ^ n) atTop (𝓝 0))
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (ht : ∀ x ∈ M, T x ∈ M) (hC : ∀ x ∈ M, C x ∈ M)
    (a b : ℂ) (ha : a ≠ 0) (u : H)
    (hx : a • u + b • T (C u) ∈ M) : u ∈ M := by
  let L : H →L[ℂ] H := (-(a⁻¹ * b)) • C
  have hL : Commute T L := by
    change T * ((-(a⁻¹ * b)) • C) = ((-(a⁻¹ * b)) • C) * T
    rw [mul_smul_comm, smul_mul_assoc, hc.eq]
  let R := T * L
  have hR (x : H) (hx : x ∈ M) : R x ∈ M := ht _ (M.smul_mem _ (hC x hx))
  have hone : u - R u ∈ M := by
    simpa [R, L, mul_apply_eq_comp, smul_add, smul_smul, ha] using M.smul_mem a⁻¹ hx
  have hiter (n : ℕ) : u - (R ^ n) u ∈ M := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := M.add_mem hone (hR _ ih)
      rw [map_sub, sub_add_sub_cancel] at h
      simpa only [pow_succ' R, mul_apply_eq_comp] using h
  have hlim : Tendsto (fun n : ℕ => u - (R ^ n) u) atTop (𝓝 (u - 0)) :=
    tendsto_const_nhds.sub (cut_transfer_decay T L hL hT u)
  simpa using hM.mem_of_tendsto hlim (Eventually.of_forall hiter)

theorem cut_power_series_preserves
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T C : H →L[ℂ] H) (a : ℕ → ℂ)
    (hs : ∀ x : H, HasSum (fun n : ℕ => a n • (T ^ n) x) (C x))
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (ht : ∀ x ∈ M, T x ∈ M) : ∀ x ∈ M, C x ∈ M := by
  intro x hx
  have hp (n : ℕ) : (T ^ n) x ∈ M := by
    induction n with
    | zero => simpa using hx
    | succ n ih => simpa only [pow_succ' T, mul_apply_eq_comp] using ht _ ih
  apply hM.mem_of_tendsto (hs x)
  exact Eventually.of_forall fun s => M.sum_mem fun i _ => M.smul_mem _ (hp i)

-- After factoring the first nonzero Taylor term of any linear combination
-- of transfers, recovering its source only requires stripping T^k.
theorem cut_isolate_leading_term
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [Nontrivial H]
    (T C : H →L[ℂ] H) (hc : Commute T C)
    (hT : ∀ r : ℝ, 0 ≤ r →
      Tendsto (fun n : ℕ => ‖T ^ n‖ * r ^ n) atTop (𝓝 0))
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (ht : ∀ x ∈ M, T x ∈ M) (hstrip : ∀ x : H, T x ∈ M → x ∈ M)
    (a : ℕ → ℂ) (hs : ∀ x : H, HasSum (fun n : ℕ => a n • (T ^ n) x) (C x))
    (k : ℕ) (b : ℂ) (hb : b ≠ 0) (u : H)
    (hx : (T ^ k) (b • u + T (C u)) ∈ M) : u ∈ M := by
  have hpow (n : ℕ) (z : H) : (T ^ n) z ∈ M → z ∈ M := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ' T, mul_apply_eq_comp]
      exact fun hz => ih (hstrip _ hz)
  apply cut_strip_transfer_unit T C hc hT M hM ht
    (cut_power_series_preserves T C a hs M hM ht) b 1 hb u
  simpa only [one_smul] using hpow k _ hx
```
