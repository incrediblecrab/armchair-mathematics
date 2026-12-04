```lean
open Filter Topology

theorem compact_root_descheduled_gap
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {K : Set H} (hK : IsCompact K) (e : H) (δ : ℝ)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ x ∈ K, ∃ y : H, ‖y‖ ≤ 1 ∧
      δ ≤ ‖inner ℂ y e‖ ∧ ∀ S : H →L[ℂ] H, Commute S T →
        ‖inner ℂ y (S x)‖ ≤ ε * ‖S‖) :
    ∃ x ∈ K, ∀ S : H →L[ℂ] H, Commute S T → δ ≤ ‖e - S x‖ := by
  have hseq (n : ℕ) := hf ((1 / 2 : ℝ)^n) (by positivity)
  choose x hx y hy hp hm using hseq
  obtain ⟨u, hu, φ, hφ, hlim⟩ := hK.tendsto_subseq hx
  refine ⟨u, hu, fun S hS => ?_⟩
  have hdist (n : ℕ) : δ ≤ ‖e - S (x n)‖ + (1 / 2 : ℝ)^n * ‖S‖ := by
    calc
      δ ≤ ‖inner ℂ (y n) e‖ := hp n
      _ = ‖inner ℂ (y n) (e - S (x n)) + inner ℂ (y n) (S (x n))‖ := by
        rw [inner_sub_right, sub_add_cancel]
      _ ≤ ‖inner ℂ (y n) (e - S (x n))‖ + ‖inner ℂ (y n) (S (x n))‖ :=
        norm_add_le _ _
      _ ≤ ‖y n‖ * ‖e - S (x n)‖ + (1 / 2 : ℝ)^n * ‖S‖ :=
        add_le_add (norm_inner_le_norm _ _) (hm n S hS)
      _ ≤ _ := add_le_add_right
        (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hy n) (norm_nonneg (e - S (x n)))) _
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpow' : Tendsto (fun k => (1 / 2 : ℝ)^(φ k)) atTop (𝓝 0) :=
    hpow.comp hφ.tendsto_atTop
  have hsub : Tendsto (fun k => e - S (x (φ k))) atTop (𝓝 (e - S u)) :=
    tendsto_const_nhds.sub (S.continuous.continuousAt.tendsto.comp hlim)
  have htotal : Tendsto (fun k => ‖e - S (x (φ k))‖ + (1 / 2 : ℝ)^(φ k) * ‖S‖)
      atTop (𝓝 ‖e - S u‖) := by
    simpa only [zero_mul, add_zero] using hsub.norm.add (hpow'.mul_const ‖S‖)
  exact (show ‖e - S u‖ ∈ Set.Ici δ from
    isClosed_Ici.mem_of_tendsto htotal (Eventually.of_forall fun k => hdist (φ k)))

theorem compact_root_descheduled_hyperinvariant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {K : Set H} (hK : IsCompact K) (hK₀ : (0 : H) ∉ K)
    (e : H) {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ x ∈ K, ∃ y : H, ‖y‖ ≤ 1 ∧
      δ ≤ ‖inner ℂ y e‖ ∧ ∀ S : H →L[ℂ] H, Commute S T →
        ‖inner ℂ y (S x)‖ ≤ ε * ‖S‖) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ S : H →L[ℂ] H, Commute S T → ∀ z ∈ M, S z ∈ M := by
  obtain ⟨x, hx, hgap⟩ := compact_root_descheduled_gap T hK e δ hf
  let V : Submodule ℂ H :=
    { carrier := {z | ∃ A : H →L[ℂ] H, Commute A T ∧ A x = z}
      zero_mem' := ⟨0, by change 0 * T = T * 0; simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
        exact ⟨A + B, by
          change (A + B) * T = T * (A + B)
          rw [add_mul, mul_add, hA.eq, hB.eq], rfl⟩
      smul_mem' := by
        rintro c _ ⟨A, hA, rfl⟩
        exact ⟨c • A, by
          change (c • A) * T = T * (c • A)
          rw [smul_mul_assoc, mul_smul_comm, hA.eq], rfl⟩ }
  have hxV : x ∈ V := ⟨1, by change 1 * T = T * 1; simp, by simp⟩
  have hV : (V : Set H) ⊆ {z : H | δ ≤ ‖e - z‖} := by
    rintro _ ⟨A, hA, rfl⟩
    exact hgap A hA
  have hsep := closure_minimal hV
    (isClosed_le continuous_const (continuous_const.sub continuous_id).norm)
  refine ⟨V.topologicalClosure, isClosed_closure, ?_, ?_, ?_⟩
  · intro hb
    have hmem : x ∈ V.topologicalClosure := subset_closure (s := (V : Set H)) hxV
    rw [hb, Submodule.mem_bot] at hmem
    exact hK₀ (hmem ▸ hx)
  · intro ht
    have he : e ∈ V.topologicalClosure := by simp [ht]
    have hh : δ ≤ ‖e - e‖ := hsep he
    exact hδ.not_ge (by simpa using hh)
  · intro S hS z hz
    have hi : (V : Set H) ⊆ S ⁻¹' closure (V : Set H) := by
      rintro _ ⟨A, hA, rfl⟩
      apply subset_closure
      exact ⟨S * A, hS.mul_left hA, rfl⟩
    exact closure_minimal hi (isClosed_closure.preimage S.continuous) hz
```
