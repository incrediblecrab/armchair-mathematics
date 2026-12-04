```lean
open Filter Topology

theorem cut_transfer_decay
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [Nontrivial H]
    (T C : H →L[ℂ] H) (hc : Commute T C)
    (hT : ∀ r : ℝ, 0 ≤ r →
      Tendsto (fun n : ℕ => ‖T ^ n‖ * r ^ n) atTop (𝓝 0)) (u : H) :
    Tendsto (fun n : ℕ => ((T * C) ^ n) u) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply squeeze_zero (fun n => norm_nonneg _)
    (fun n => show ‖((T * C) ^ n) u‖ ≤ (‖T ^ n‖ * ‖C‖ ^ n) * ‖u‖ from ?_)
  · calc
      ‖((T * C) ^ n) u‖ ≤ ‖(T * C) ^ n‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖T ^ n‖ * ‖C‖ ^ n) * ‖u‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [hc.mul_pow]
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (norm_nonneg _))
  · simpa using (hT ‖C‖ (norm_nonneg _)).mul_const ‖u‖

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

-- Designed for an infinite block transfer B = ∏ (1 + T ^ d_j),
-- d₀ = 1 < d₁ < ... . Then v = B u, C = (B - 1)/T and
-- D = (C - 1)/T are given by convergent power series, not operator inverses.
-- The cancellation case α + β = 0 requires stripping T once.
theorem cut_isolate_two_transferred_products
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [Nontrivial H]
    (T C D : H →L[ℂ] H) (hTC : Commute T C) (hTD : Commute T D)
    (hT : ∀ r : ℝ, 0 ≤ r →
      Tendsto (fun n : ℕ => ‖T ^ n‖ * r ^ n) atTop (𝓝 0))
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (ht : ∀ x ∈ M, T x ∈ M) (hC : ∀ x ∈ M, C x ∈ M)
    (hD : ∀ x ∈ M, D x ∈ M) (hstrip : ∀ x : H, T x ∈ M → x ∈ M)
    (u v : H) (hv : v = u + T (C u)) (hu : C u = u + T (D u))
    (α β : ℂ) (hne : α ≠ 0 ∨ β ≠ 0) (hx : α • u + β • v ∈ M) :
    u ∈ M ∧ v ∈ M := by
  have hs : (α + β) • u + β • T (C u) ∈ M := by
    simpa only [hv, smul_add, add_smul, add_assoc] using hx
  have hmu : u ∈ M := by
    by_cases hz : α + β = 0
    · have hb : β ≠ 0 := by
        rintro rfl
        simp_all
      have hh : β • T (C u) ∈ M := by simpa [hz] using hs
      have hcu := hstrip (C u) (by simpa [smul_smul, hb] using M.smul_mem β⁻¹ hh)
      apply cut_strip_transfer_unit T D hTD hT M hM ht hD 1 1 one_ne_zero u
      simpa only [one_smul, ← hu] using hcu
    · exact cut_strip_transfer_unit T C hTC hT M hM ht hC _ _ hz u hs
  exact ⟨hmu, hv ▸ M.add_mem hmu (ht _ (hC u hmu))⟩
```
