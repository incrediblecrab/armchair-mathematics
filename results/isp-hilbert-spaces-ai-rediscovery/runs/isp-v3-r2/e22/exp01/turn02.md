```lean
open Filter Topology
open scoped BigOperators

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
    change δ ≤ ‖v - A u‖
    have hk : Tendsto (fun _ : ℕ => ‖v - A u‖) atTop (𝓝 ‖v - A u‖) :=
      tendsto_const_nhds
    have hl : Tendsto (fun n => ‖v - A u‖ + ‖f n (A u)‖) atTop (𝓝 ‖v - A u‖) := by
      simpa using hk.add (hvan A hA).norm
    apply ge_of_tendsto hl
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

theorem finite_rank_trace_independent
    {H ι κ : Type*} [AddCommGroup H] [Module ℂ H] [Fintype ι] [Fintype κ]
    (a : ι → H) (f : ι → H →ₗ[ℂ] ℂ) (b : κ → H) (g : κ → H →ₗ[ℂ] ℂ)
    (h : ∀ x, ∑ i, f i x • a i = ∑ j, g j x • b j) :
    ∑ i, f i (a i) = ∑ j, g j (b j) := by
  classical
  let W := Submodule.span ℂ (Set.range a ∪ Set.range b)
  haveI : FiniteDimensional ℂ W :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range a).union (Set.finite_range b))
  let a' (i : ι) : W := ⟨a i, Submodule.subset_span (Or.inl ⟨i, rfl⟩)⟩
  let b' (j : κ) : W := ⟨b j, Submodule.subset_span (Or.inr ⟨j, rfl⟩)⟩
  have hW (x : H) : ∑ i, f i x • a' i = ∑ j, g j x • b' j := by
    apply Subtype.ext
    simpa [a', b'] using h x
  let e := Module.finBasis ℂ W
  have diag {σ : Type*} [Fintype σ] (c : σ → W) (l : σ → H →ₗ[ℂ] ℂ) :
      ∑ i, l i (c i : H) = ∑ k, e.coord k (∑ i, l i (e k : H) • c i) := by
    calc
      _ = ∑ i, ∑ k, e.repr (c i) k * l i (e k : H) := by
        apply Finset.sum_congr rfl
        intro i _
        let F := (l i).comp W.subtype
        change F (c i) = ∑ k, e.repr (c i) k * F (e k)
        have hi := congrArg (fun z : W => F z) (e.sum_repr (c i))
        simpa only [map_sum, map_smul, smul_eq_mul] using hi.symm
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        simp only [map_sum, map_smul, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        exact mul_comm _ _
  calc
    ∑ i, f i (a i) = ∑ k, e.coord k (∑ i, f i (e k : H) • a' i) := diag a' f
    _ = ∑ k, e.coord k (∑ j, g j (e k : H) • b' j) :=
      Finset.sum_congr rfl fun k _ => congrArg (fun w : W => e.coord k w) (hW (e k : H))
    _ = ∑ j, g j (b j) := (diag b' g).symm
```
