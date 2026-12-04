```lean
open Filter Topology in
theorem invariant_of_precompact_filtered_cut
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T B : H →L[ℂ] H) (A F : ℕ → H →L[ℂ] H)
    (M : ℕ → Submodule ℂ H) (x : ℕ → H) (a b : H) (C δ : ℝ)
    (hB : B ≠ 0) (hcomm : ∀ z, B (T z) = T (B z))
    (hA : ∀ z, Tendsto (fun n => A n z) atTop (𝓝 (T z)))
    (hbound : ∀ n z, ‖A n z‖ ≤ C * ‖z‖)
    (hF : ∀ y, Tendsto (fun n => (F n).adjoint y) atTop (𝓝 (B.adjoint y)))
    (hinv : ∀ n z, z ∈ M n → A n z ∈ M n)
    (hcut : ∀ n, F n (x n) ∈ M n)
    (hx : ∀ n, ‖x n‖ ≤ 1) (hδ : 0 < δ)
    (ha : ∀ n, δ ≤ ‖inner ℂ a (x n)‖)
    (hb : ∀ n z, z ∈ M n → δ ≤ ‖b - z‖)
    (K : Set H) (hK : IsCompact K) (hKx : ∀ n, F n (x n) ∈ K) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ z ∈ M, T z ∈ M := by
  obtain ⟨w, _, φ, hφ, hwlim⟩ := hK.tendsto_subseq hKx
  have hfilt : Tendsto (fun n => F (φ n) (x (φ n))) atTop (𝓝 w) := hwlim
  by_cases hw : w = 0
  · subst w
    -- A vanishing filtered limit is useful too: the pin separates a from ran B*.
    have hfar (y : H) : δ ≤ ‖a - B.adjoint y‖ := by
      have h₁ : Tendsto (fun n => ‖a - (F (φ n)).adjoint y‖) atTop
          (𝓝 ‖a - B.adjoint y‖) :=
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)).sub
          ((hF y).comp hφ.tendsto_atTop)).norm
      have hc : Continuous (fun z : H => inner ℂ y z) := by fun_prop
      have h₂ : Tendsto (fun n => inner ℂ y (F (φ n) (x (φ n)))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (hc.tendsto 0).comp hfilt
      have hl : Tendsto
          (fun n => ‖a - (F (φ n)).adjoint y‖ + ‖inner ℂ y (F (φ n) (x (φ n)))‖)
          atTop (𝓝 ‖a - B.adjoint y‖) := by
        simpa only [norm_zero, add_zero] using h₁.add h₂.norm
      apply ge_of_tendsto hl
      apply Eventually.of_forall
      intro n
      have he : inner ℂ a (x (φ n)) =
          inner ℂ (a - (F (φ n)).adjoint y) (x (φ n)) +
            inner ℂ y (F (φ n) (x (φ n))) := by
        rw [inner_sub_left, (F (φ n)).adjoint_inner_left, sub_add_cancel]
      calc
        δ ≤ ‖inner ℂ a (x (φ n))‖ := ha _
        _ = _ := congrArg norm he
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by
          apply add_le_add _ le_rfl
          calc
            _ ≤ ‖a - (F (φ n)).adjoint y‖ * ‖x (φ n)‖ := norm_inner_le_norm _ _
            _ ≤ _ := by
              simpa only [mul_one] using
                mul_le_mul_of_nonneg_left (hx (φ n)) (norm_nonneg (a - (F (φ n)).adjoint y))
    let L := (LinearMap.range B.adjoint.toLinearMap).topologicalClosure
    have hs : (LinearMap.range B.adjoint.toLinearMap : Set H) ⊆
        {z : H | δ ≤ ‖a - z‖} := by
      rintro _ ⟨y, rfl⟩
      exact hfar y
    have hp : L ≠ ⊤ := by
      intro he
      have hm : a ∈ L := by rw [he]; trivial
      have hc : IsClosed {z : H | δ ≤ ‖a - z‖} :=
        isClosed_le continuous_const (by fun_prop)
      have hh : δ ≤ ‖a - a‖ := closure_minimal hs hc hm
      exact hδ.not_ge (by simpa using hh)
    haveI : IsClosed (L : Set H) := isClosed_closure
    letI : CompleteSpace L := IsClosed.completeSpace_coe
    have hne : Lᗮ ≠ ⊥ := fun h => hp (Submodule.orthogonal_eq_bot_iff.mp h)
    have hle : Lᗮ ≤ LinearMap.ker B.toLinearMap := by
      intro z hz
      have hm : B.adjoint (B z) ∈ L :=
        subset_closure (show B.adjoint (B z) ∈ LinearMap.range B.adjoint.toLinearMap
          from ⟨B z, rfl⟩)
      have hh := (L.mem_orthogonal z).mp hz _ hm
      rw [B.adjoint_inner_left] at hh
      change B z = 0
      simpa using hh
    refine ⟨LinearMap.ker B.toLinearMap, B.isClosed_ker, ?_, ?_, ?_⟩
    · intro he
      rw [he] at hle
      exact hne (le_antisymm hle bot_le)
    · intro he
      apply hB
      ext z
      have hm : z ∈ LinearMap.ker B.toLinearMap := by rw [he]; trivial
      exact hm
    · intro z hz
      change B z = 0 at hz
      change B (T z) = 0
      rw [hcomm, hz, map_zero]
  · let D : Submodule ℂ H :=
      { carrier := {z | ∃ v : ℕ → H, (∀ n, v n ∈ M (φ n)) ∧ Tendsto v atTop (𝓝 z)}
        zero_mem' := ⟨fun _ => 0, fun n => (M (φ n)).zero_mem, tendsto_const_nhds⟩
        add_mem' := by
          rintro z t ⟨v, hv, hl⟩ ⟨s, hs, ht⟩
          exact ⟨fun n => v n + s n, fun n => (M _).add_mem (hv n) (hs n), hl.add ht⟩
        smul_mem' := by
          rintro c z ⟨v, hv, hl⟩
          exact ⟨fun n => c • v n, fun n => (M _).smul_mem _ (hv n),
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c)).smul hl⟩ }
    have hi (z : H) (hz : z ∈ D) : T z ∈ D := by
      obtain ⟨v, hv, hl⟩ := hz
      refine ⟨fun n => A (φ n) (v n), fun n => hinv _ _ (hv n), ?_⟩
      have hd : Tendsto (fun n => v n - z) atTop (𝓝 0) := by
        simpa using hl.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => z) atTop (𝓝 z))
      have he : Tendsto (fun n => A (φ n) (v n - z)) atTop (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        apply squeeze_zero (fun n => norm_nonneg _) (fun n => hbound (φ n) (v n - z))
        simpa using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C)).mul hd.norm
      simpa only [Function.comp_apply, map_sub, sub_add_cancel, zero_add] using
        he.add ((hA z).comp hφ.tendsto_atTop)
    have hspan : orbitSpan T w ≤ D := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      induction k with
      | zero => exact ⟨_, fun n => hcut (φ n), hfilt⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hi _ ih
    have hs : (orbitSpan T w : Set H) ⊆ {z : H | δ ≤ ‖b - z‖} := by
      intro z hz
      obtain ⟨v, hv, hl⟩ := hspan hz
      apply ge_of_tendsto
        (((tendsto_const_nhds : Tendsto (fun _ : ℕ => b) atTop (𝓝 b)).sub hl).norm)
      exact Eventually.of_forall (fun n => hb (φ n) _ (hv n))
    apply (exists_invariant_iff_exists_noncyclic T).mpr
    refine ⟨w, hw, fun he => ?_⟩
    have hm : b ∈ orbitClosure T w := by rw [he]; trivial
    have hc : IsClosed {z : H | δ ≤ ‖b - z‖} :=
      isClosed_le continuous_const (by fun_prop)
    have hh : δ ≤ ‖b - b‖ := closure_minimal hs hc hm
    exact hδ.not_ge (by simpa using hh)
```
