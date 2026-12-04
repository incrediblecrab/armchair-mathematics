```lean
open Filter Topology in
theorem common_invariant_of_dually_bounded_interpolation
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : ℕ → H →L[ℂ] H) (u x a v : H) (hv : v ≠ 0)
    (hinterp : ∀ f : H →L[ℂ] ℂ,
      Tendsto (fun m => f (B m u)) atTop (𝓝 (f x)))
    (hprobe : ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) (s : H),
      ‖inner ℂ v (B m s)‖ ≤ K * ‖s‖)
    (hmix : ∀ n m, A n (B m u) = B m (A n u))
    (hsmall : Tendsto (fun n => A n u) atTop (𝓝 0))
    (C δ : ℝ) (hbound : ∀ n, ‖A n x‖ ≤ C) (hδ : 0 < δ)
    (hpin : ∀ n, δ ≤ ‖inner ℂ a (A n x)‖) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ T : H →L[ℂ] H, (∀ (m : ℕ) (s : H), T (B m s) = B m (T s)) →
        ∀ y ∈ M, T y ∈ M := by
  let D : Submodule ℂ H :=
    { carrier := {z | ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) (s : H),
          ‖inner ℂ z (B m s)‖ ≤ K * ‖s‖}
      zero_mem' := ⟨0, le_rfl, by simp⟩
      add_mem' := by
        rintro y z ⟨K, hK, hy⟩ ⟨L, hL, hz⟩
        refine ⟨K + L, add_nonneg hK hL, fun m s => ?_⟩
        rw [inner_add_left, add_mul]
        exact (norm_add_le _ _).trans (add_le_add (hy m s) (hz m s))
      smul_mem' := by
        rintro c z ⟨K, hK, hz⟩
        refine ⟨‖c‖ * K, mul_nonneg (norm_nonneg _) hK, fun m s => ?_⟩
        simpa [inner_smul_left, mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left (hz m s) (norm_nonneg c) }
  have hfar : (D : Set H) ⊆ {z : H | δ ≤ ‖a - z‖ * C} := by
    rintro z ⟨K, _, hz⟩
    have hestimate (n : ℕ) : ‖inner ℂ z (A n x)‖ ≤ K * ‖A n u‖ := by
      let f : H →L[ℂ] ℂ := ((InnerProductSpace.toDual ℂ H) z).comp (A n)
      apply le_of_tendsto (hinterp f).norm
      apply Filter.Eventually.of_forall
      intro m
      change ‖inner ℂ z (A n (B m u))‖ ≤ K * ‖A n u‖
      rw [hmix n m]
      exact hz m (A n u)
    have ht : Tendsto (fun n => ‖a - z‖ * C + K * ‖A n u‖) atTop
        (𝓝 (‖a - z‖ * C)) := by
      simpa only [norm_zero, mul_zero, add_zero] using
        (tendsto_const_nhds (x := ‖a - z‖ * C)).add
          ((tendsto_const_nhds (x := K)).mul hsmall.norm)
    apply ge_of_tendsto ht
    apply Filter.Eventually.of_forall
    intro n
    calc
      δ ≤ ‖inner ℂ a (A n x)‖ := hpin n
      _ = ‖inner ℂ (a - z) (A n x) + inner ℂ z (A n x)‖ := by
        rw [inner_sub_left, sub_add_cancel]
      _ ≤ ‖inner ℂ (a - z) (A n x)‖ + ‖inner ℂ z (A n x)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hbound n) (norm_nonneg _))) (hestimate n)
  have haD : a ∉ D.topologicalClosure := by
    intro hm
    have hc : IsClosed {z : H | δ ≤ ‖a - z‖ * C} :=
      isClosed_le continuous_const (by fun_prop)
    have hh : δ ≤ ‖a - a‖ * C := closure_minimal hfar hc hm
    exact hδ.not_ge (by simpa using hh)
  obtain ⟨f, hfa, hf⟩ :=
    normalized_annihilator_of_notMem D.topologicalClosure isClosed_closure a haD
  let w := (InnerProductSpace.toDual ℂ H).symm f
  have hrep (t : H) : inner ℂ w t = f t :=
    DFunLike.congr_fun ((InnerProductSpace.toDual ℂ H).apply_symm_apply f) t
  have hw : w ≠ 0 := by
    intro he
    have hh := (hrep a).trans hfa
    simp [he] at hh
  have hwD : w ∈ Dᗮ := by
    apply (D.mem_orthogonal _).mpr
    intro z hz
    have hz' : f z = 0 := hf (show z ∈ D.topologicalClosure from subset_closure hz)
    apply norm_eq_zero.mp
    rw [norm_inner_symm, hrep, hz', norm_zero]
  refine ⟨Dᗮ, D.isClosed_orthogonal, ?_, ?_, ?_⟩
  · intro he
    rw [he] at hwD
    exact hw (by simpa using hwD)
  · intro he
    have hvD : v ∈ D := hprobe
    rw [(D.orthogonal_eq_top_iff).mp he] at hvD
    exact hv (by simpa using hvD)
  · intro T hT y hy
    apply (D.mem_orthogonal _).mpr
    rintro z ⟨K, hK, hz⟩
    have hTz : T.adjoint z ∈ D := by
      refine ⟨K * ‖T‖, mul_nonneg hK (norm_nonneg _), fun m s => ?_⟩
      rw [T.adjoint_inner_left, hT m s]
      calc
        ‖inner ℂ z (B m (T s))‖ ≤ K * ‖T s‖ := hz m (T s)
        _ ≤ K * (‖T‖ * ‖s‖) := mul_le_mul_of_nonneg_left (T.le_opNorm s) hK
        _ = _ := (mul_assoc _ _ _).symm
    rw [← T.adjoint_inner_left]
    exact (D.mem_orthogonal _).mp hy _ hTz
```
