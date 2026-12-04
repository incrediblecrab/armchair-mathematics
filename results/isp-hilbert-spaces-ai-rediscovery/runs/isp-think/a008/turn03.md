```lean
open Filter Topology in
theorem invariant_of_compact_squeezed_by_seminorms
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T C : H →L[ℂ] H) (hC : C ≠ 0)
    (hcompact : ∀ R : ℝ, IsCompact (closure (C '' Metric.closedBall (0 : H) R)))
    (p : ℕ → Seminorm ℂ H) (hlower : ∀ j x, ‖x‖ ≤ p j x)
    (b : ℝ) (hb : 0 ≤ b) (hT : ∀ j x, p j (T x) ≤ b * p j x)
    (hsqueeze : ∀ a : ℝ, ∀ᶠ j in atTop, ∀ x : H, a * p j (C x) ≤ p j x) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  classical
  by_contra hnone
  have hall := (no_invariant_iff_all_nonzero_cyclic T).mp hnone
  obtain ⟨u, hu⟩ : ∃ u : H, C u ≠ 0 := by
    by_contra! h
    exact hC (by ext x; exact h x)
  have hcu := norm_pos_iff.mpr hu
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr (fun he => hu (by rw [he, map_zero]))
  let U : Set H := {w | ‖u‖ / 2 < ‖w‖ ∧ ‖w‖ < ‖u‖ + 1 ∧ ‖C u‖ / 2 < ‖C w‖}
  have ho : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_const C.continuous.norm))
  have huU : u ∈ U := ⟨by linarith, by linarith, by linarith⟩
  let d (j : ℕ) := sInf ((p j) '' U)
  have hne (j : ℕ) : ((p j) '' U).Nonempty := ⟨_, u, huU, rfl⟩
  have hlo (j : ℕ) : ‖u‖ / 2 ∈ lowerBounds ((p j) '' U) := by
    rintro _ ⟨w, hw, rfl⟩
    exact hw.1.le.trans (hlower j w)
  have hd (j : ℕ) : 0 < d j :=
    lt_of_lt_of_le (half_pos hnu) (le_csInf (hne j) (hlo j))
  have hchoose (j : ℕ) : ∃ z ∈ U, p j z < 2 * d j := by
    by_contra! h
    have hbad : 2 * d j ≤ d j := by
      apply le_csInf (hne j)
      rintro _ ⟨z, hz, rfl⟩
      exact h z hz
    linarith [hd j]
  choose z hz hmin using hchoose
  have hmem (j : ℕ) :
      C (z j) ∈ closure (C '' Metric.closedBall (0 : H) (‖u‖ + 1)) := by
    apply subset_closure
    refine ⟨z j, Metric.mem_closedBall.mpr ?_, rfl⟩
    simpa using (hz j).2.1.le
  obtain ⟨v, _, s, hs, hvlim⟩ := (hcompact (‖u‖ + 1)).tendsto_subseq hmem
  have hcv : ‖C u‖ / 2 ≤ ‖v‖ :=
    ge_of_tendsto hvlim.norm (Eventually.of_forall (fun i => (hz (s i)).2.2.le))
  have hv : v ≠ 0 := by
    intro he
    rw [he, norm_zero] at hcv
    linarith

  let D : Submodule ℂ H :=
    { carrier := {y | ∃ (A : H →L[ℂ] H) (L : ℝ), A v = y ∧
          0 ≤ L ∧ ∀ j x, p j (A x) ≤ L * p j x}
      zero_mem' := ⟨0, 0, rfl, le_rfl, fun j x => by simp⟩
      add_mem' := by
        rintro _ _ ⟨A, L, rfl, hL, hA⟩ ⟨B, R, rfl, hR, hB⟩
        refine ⟨A + B, L + R, rfl, add_nonneg hL hR, fun j x => ?_⟩
        change p j (A x + B x) ≤ _
        rw [add_mul]
        exact (map_add_le_add (p j) _ _).trans (add_le_add (hA j x) (hB j x))
      smul_mem' := by
        rintro a _ ⟨A, L, rfl, hL, hA⟩
        refine ⟨a • A, ‖a‖ * L, rfl, mul_nonneg (norm_nonneg _) hL, fun j x => ?_⟩
        change p j (a • A x) ≤ _
        rw [map_smul_eq_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hA j x) (norm_nonneg _) }
  have hit (n : ℕ) : ((T : H → H)^[n]) v ∈ D := by
    induction n with
    | zero => exact ⟨ContinuousLinearMap.id ℂ H, 1, rfl, zero_le_one, fun j x => by simp⟩
    | succ n ih =>
      obtain ⟨A, L, he, hL, hA⟩ := ih
      refine ⟨T.comp A, b * L, ?_, mul_nonneg hb hL, fun j x => ?_⟩
      · change T (A v) = _
        rw [he, Function.iterate_succ_apply']
      · change p j (T (A x)) ≤ _
        rw [mul_assoc]
        exact (hT j (A x)).trans (mul_le_mul_of_nonneg_left (hA j x) hb)
  have hle : orbitClosure T v ≤ D.topologicalClosure :=
    orbitClosure_le_of_iterates_mem T v _ isClosed_closure (fun n =>
      subset_closure (show ((T : H → H)^[n]) v ∈ (D : Set H) from hit n))
  rw [hall v hv] at hle
  have hcl : u ∈ closure (D : Set H) := hle (show u ∈ (⊤ : Submodule ℂ H) from trivial)
  obtain ⟨y, hyD, hyU⟩ : ∃ y ∈ D, y ∈ U := by
    by_contra! hh
    exact (closure_minimal (show (D : Set H) ⊆ Uᶜ from hh) ho.isClosed_compl hcl) huU
  obtain ⟨A, L, he, hL, hA⟩ := hyD
  have hlim : Tendsto (fun i => A (C (z (s i)))) atTop (𝓝 (A v)) :=
    (A.continuous.tendsto _).comp hvlim
  have hnear : ∀ᶠ i in atTop, A (C (z (s i))) ∈ U :=
    hlim.eventually (ho.mem_nhds (he.symm ▸ hyU))
  obtain ⟨i, hi, hshrink⟩ :=
    (hnear.and (hs.tendsto_atTop.eventually (hsqueeze (2 * L)))).exists
  have h1 : d (s i) ≤ p (s i) (A (C (z (s i)))) :=
    csInf_le ⟨_, hlo (s i)⟩ ⟨_, hi, rfl⟩
  have h2 := hA (s i) (C (z (s i)))
  have h3 := hshrink (z (s i))
  linarith [hmin (s i)]
```
