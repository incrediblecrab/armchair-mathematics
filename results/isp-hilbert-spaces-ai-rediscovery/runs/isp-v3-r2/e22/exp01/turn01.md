```lean
open Filter Topology

theorem pinned_commutant_certificate
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (u v : H) (hu : u ≠ 0)
    (f : ℕ → H →L[ℂ] ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ n, ‖f n‖ ≤ 1) (hpin : ∀ n, δ ≤ ‖f n v‖)
    (hvan : ∀ A : H →L[ℂ] H, (∀ z, A (T z) = T (A z)) →
      Tendsto (fun n => f n (A u)) atTop (𝓝 0)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ u ∈ M ∧ v ∉ M ∧
      M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ A : H →L[ℂ] H, (∀ z, A (T z) = T (A z)) → ∀ x ∈ M, A x ∈ M := by
  let S : Submodule ℂ H :=
    { carrier := {x | ∃ A : H →L[ℂ] H, (∀ z, A (T z) = T (A z)) ∧ A u = x}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
        exact ⟨A + B, fun z => by simp [hA, hB], by simp⟩
      smul_mem' := by
        rintro c _ ⟨A, hA, rfl⟩
        exact ⟨c • A, fun z => by simp [hA], by simp⟩ }
  let M := S.topologicalClosure
  have hc : IsClosed (M : Set H) := by
    change IsClosed (closure (S : Set H))
    exact isClosed_closure
  have huS : u ∈ S := ⟨ContinuousLinearMap.id ℂ H, fun _ => rfl, rfl⟩
  have hum : u ∈ M := subset_closure huS
  have hsep : (S : Set H) ⊆ {x | δ ≤ ‖v - x‖} := by
    rintro _ ⟨A, hA, rfl⟩
    have hk : Tendsto (fun _ : ℕ => ‖v - A u‖) atTop (𝓝 ‖v - A u‖) :=
      tendsto_const_nhds
    have hl : Tendsto (fun n => ‖v - A u‖ + ‖f n (A u)‖) atTop (𝓝 ‖v - A u‖) := by
      simpa using hk.add (hvan A hA).norm
    apply le_of_tendsto hl
    filter_upwards [] with n
    calc
      δ ≤ ‖f n v‖ := hpin n
      _ = ‖f n (v - A u) + f n (A u)‖ := by rw [map_sub, sub_add_cancel]
      _ ≤ ‖f n (v - A u)‖ + ‖f n (A u)‖ := norm_add_le _ _
      _ ≤ ‖v - A u‖ + ‖f n (A u)‖ := by
        have h₁ := (f n).le_opNorm (v - A u)
        have h₂ := mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg (v - A u))
        linarith
  have hvm : v ∉ M := by
    intro hv
    have h : δ ≤ ‖v - v‖ :=
      closure_minimal hsep
        (isClosed_le continuous_const (continuous_const.sub continuous_id).norm) hv
    exact hδ.not_ge (by simpa using h)
  refine ⟨M, hc, hum, hvm, ?_, ?_, ?_⟩
  · intro h
    exact hu (by simpa [h] using hum)
  · intro h
    exact hvm (by simp [h])
  · intro A hA x hx
    have hs : (S : Set H) ⊆ A ⁻¹' (M : Set H) := by
      rintro _ ⟨B, hB, rfl⟩
      change A (B u) ∈ closure (S : Set H)
      apply subset_closure
      exact ⟨A.comp B, fun z => by
        change A (B (T z)) = T (A (B z))
        rw [hB, hA], rfl⟩
    exact closure_minimal hs (hc.preimage A.continuous) hx
```
