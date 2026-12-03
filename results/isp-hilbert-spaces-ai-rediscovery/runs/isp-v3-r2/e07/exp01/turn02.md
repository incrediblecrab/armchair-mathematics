```lean
open Filter Topology

theorem summable_cut_path_gives_invariant
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (Q : ℕ → H →L[ℂ] H) (u : ℕ → H) (h : H) {δ : ℝ}
    (hδ : 0 < δ) (hpin : ∀ j, δ ≤ ‖h - Q j h‖)
    (hfix : ∀ j, Q j (u j) = u j) (hunit : ∀ j, ‖u j‖ = 1)
    (hstep : Summable fun j => dist (u j) (u (j + 1)))
    (hcontract : ∀ (j : ℕ) (v : H), ‖v - Q j v‖ ≤ ‖v‖)
    (hleak : Tendsto (fun j => ‖(1 - Q j) * T * Q j‖) atTop (𝓝 0)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  let R (j : ℕ) : H →L[ℂ] H := 1 - Q j
  have hR (j : ℕ) (v : H) : ‖R j v‖ ≤ ‖v‖ := hcontract j v
  let M : Submodule ℂ H :=
    { carrier := {v | Tendsto (fun j => R j v) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := by
        intro v w hv hw
        change Tendsto (fun j => R j v) atTop (𝓝 0) at hv
        change Tendsto (fun j => R j w) atTop (𝓝 0) at hw
        change Tendsto (fun j => R j (v + w)) atTop (𝓝 0)
        simpa only [map_add, add_zero] using hv.add hw
      smul_mem' := by
        intro a v hv
        change Tendsto (fun j => R j v) atTop (𝓝 0) at hv
        change Tendsto (fun j => R j (a • v)) atTop (𝓝 0)
        simpa only [map_smul, smul_zero] using hv.const_smul a }
  have hclosed : IsClosed (M : Set H) := by
    suffices heq : closure (M : Set H) = (M : Set H) by
      rw [← heq]
      exact isClosed_closure
    refine Set.Subset.antisymm ?_ subset_closure
    intro v hv
    change Tendsto (fun j => R j v) atTop (𝓝 0)
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨w, hw, hvw⟩ := Metric.mem_closure_iff.mp hv (ε / 2) (half_pos hε)
    have hw' : Tendsto (fun j => R j w) atTop (𝓝 0) := hw
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hw' (ε / 2) (half_pos hε)
    refine ⟨N, fun j hj => ?_⟩
    have hb := hN j hj
    rw [dist_zero_right] at hb ⊢
    rw [dist_eq_norm] at hvw
    calc
      ‖R j v‖ = ‖R j (v - w) + R j w‖ := by rw [map_sub, sub_add_cancel]
      _ ≤ ‖R j (v - w)‖ + ‖R j w‖ := norm_add_le _ _
      _ ≤ ‖v - w‖ + ‖R j w‖ := add_le_add (hR j _) le_rfl
      _ < ε := by linarith
  have hC : CauchySeq u := by
    first
    | exact cauchySeq_of_summable_dist hstep
    | apply cauchySeq_of_summable_dist
      simpa only [dist_comm] using hstep
    | exact?
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hC
  have hx1 : ‖x‖ = 1 := by
    apply tendsto_nhds_unique hx.norm
    simpa only [hunit] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have hxM : x ∈ M := by
    have hc : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
    have hd : Tendsto (fun j => ‖x - u j‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using (hc.sub hx).norm
    have hb (j : ℕ) : ‖R j x‖ ≤ ‖x - u j‖ := by
      have hz : R j (u j) = 0 := by
        change u j - Q j (u j) = 0
        rw [hfix, sub_self]
      simpa only [map_sub, hz, sub_zero] using hR j (x - u j)
    change Tendsto (fun j => R j x) atTop (𝓝 0)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero] using squeeze_zero (fun j => norm_nonneg _) hb hd
  refine ⟨M, hclosed, ?_, ?_, ?_⟩
  · intro he
    have hx0 : x = 0 := by simpa only [he, Submodule.mem_bot] using hxM
    simpa [hx0] using hx1
  · intro he
    have hh : h ∈ M := by simp [he]
    have hh' : Tendsto (fun j => R j h) atTop (𝓝 0) := hh
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hh' δ hδ
    have hb := hN N le_rfl
    rw [dist_zero_right] at hb
    exact (not_lt_of_ge (hpin N)) hb
  · intro v hv
    have hv' : Tendsto (fun j => R j v) atTop (𝓝 0) := hv
    have h₁ : Tendsto (fun j => ‖T‖ * ‖R j v‖) atTop (𝓝 0) := by
      simpa using hv'.norm.const_mul ‖T‖
    have h₂ : Tendsto (fun j => ‖R j * T * Q j‖ * ‖v‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using hleak.mul_const ‖v‖
    have hb (j : ℕ) :
        ‖R j (T v)‖ ≤ ‖T‖ * ‖R j v‖ + ‖R j * T * Q j‖ * ‖v‖ := by
      have he : R j v + Q j v = v := sub_add_cancel v (Q j v)
      calc
        ‖R j (T v)‖ = ‖R j (T (R j v)) + R j (T (Q j v))‖ := by
          rw [← (R j).map_add, ← T.map_add, he]
        _ ≤ ‖R j (T (R j v))‖ + ‖R j (T (Q j v))‖ := norm_add_le _ _
        _ ≤ _ := add_le_add ((hR j _).trans (T.le_opNorm _))
          ((R j * T * Q j).le_opNorm v)
    change Tendsto (fun j => R j (T v)) atTop (𝓝 0)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero] using
      squeeze_zero (fun j => norm_nonneg _) hb (by simpa using h₁.add h₂)

theorem compression_cut_leakage_le
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T P₀ Q : H →L[ℂ] H)
    (hpq : P₀ * Q = Q) (hqp : Q * P₀ = Q) (hcontract : ‖Q‖ ≤ 1)
    (hcut : Q * (P₀ * T * Q) = P₀ * T * Q) :
    ‖(1 - Q) * T * Q‖ ≤ ‖(1 - P₀) * T * P₀‖ := by
  have he : Q * T * Q = P₀ * T * Q := by
    simpa only [← mul_assoc, hqp] using hcut
  have hid : (1 - Q) * T * Q = ((1 - P₀) * T * P₀) * Q := by
    calc
      _ = T * Q - Q * T * Q := by noncomm_ring
      _ = T * Q - P₀ * T * Q := by rw [he]
      _ = (1 - P₀) * T * Q := by noncomm_ring
      _ = ((1 - P₀) * T * P₀) * Q := by rw [mul_assoc, hpq]
  calc
    ‖(1 - Q) * T * Q‖ = ‖((1 - P₀) * T * P₀) * Q‖ := congrArg norm hid
    _ ≤ ‖(1 - P₀) * T * P₀‖ * ‖Q‖ := norm_mul_le _ _
    _ ≤ ‖(1 - P₀) * T * P₀‖ := mul_le_of_le_one_right (norm_nonneg _) hcontract
```
