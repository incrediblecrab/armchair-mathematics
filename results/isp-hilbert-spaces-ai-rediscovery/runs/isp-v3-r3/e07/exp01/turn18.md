```lean
abbrev ShiftSeq (E : Type) [NormedAddCommGroup E] := ↥(lp (fun _ : ℕ => E) 2)

theorem shift_orbitClosure_iff_coefficient
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (B : ShiftSeq E →L[ℂ] ShiftSeq E) (hB : ∀ z n, B z n = z (n + 1))
    (M : Submodule ℂ (ShiftSeq E)) (hi : ∀ z ∈ M, B z ∈ M)
    (hb : ∀ z ∈ M, ‖B z‖ ≤ (1 / 2 : ℝ) * ‖z‖)
    (v w : ShiftSeq E) (hv : v ∈ M) (hw : w ∈ M) :
    w ∈ orbitClosure B v ↔
      w 0 ∈ closure (Submodule.span ℂ (Set.range fun n : ℕ => v n) : Set E) := by
  let C := Submodule.span ℂ (Set.range fun n : ℕ => v n)
  let F := lp.evalCLM ℂ (fun _ : ℕ => E) 2 0
  have coord (n j : ℕ) : (((B : ShiftSeq E → ShiftSeq E)^[n]) v) j = v (j + n) := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', hB, ih]
      congr 1 <;> omega
  have ev (n : ℕ) : F (((B : ShiftSeq E → ShiftSeq E)^[n]) v) = v n := by
    simpa only [Nat.zero_add] using coord n 0
  have inSpan (n : ℕ) : ((B : ShiftSeq E → ShiftSeq E)^[n]) v ∈ orbitSpan B v :=
    Submodule.subset_span ⟨n, rfl⟩
  have image : (orbitSpan B v).map F.toLinearMap = C := by
    apply le_antisymm
    · apply Submodule.map_le_iff_le_comap.mpr
      apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      change F (((B : ShiftSeq E → ShiftSeq E)^[n]) v) ∈ C
      rw [ev]
      exact Submodule.subset_span ⟨n, rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      exact ⟨_, inSpan n, ev n⟩
  have hsub : orbitSpan B v ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero => exact hv
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hi _ ih
  have nsq (z : ShiftSeq E) : ‖z‖ ^ 2 = ∑' n : ℕ, ‖z n‖ ^ 2 := by
    simpa using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z)
  have control (z : ShiftSeq E) (hz : z ∈ M) : ‖z‖ ≤ 2 * ‖z 0‖ := by
    have hs : Summable (fun n : ℕ => ‖z n‖ ^ 2) := by
      simpa using ((memℓp_gen_iff (p := 2) (by norm_num)).mp z.property)
    have he : ‖z‖ ^ 2 = ‖z 0‖ ^ 2 + ‖B z‖ ^ 2 := by
      rw [nsq z, nsq (B z)]
      simpa only [hB] using hs.tsum_eq_zero_add
    have hh := pow_le_pow_left₀ (norm_nonneg _) (hb z hz) 2
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith [sq_nonneg ‖z 0‖]
  change w ∈ orbitClosure B v ↔ w 0 ∈ closure (C : Set E)
  constructor
  · intro hm
    have hle : orbitClosure B v ≤ C.topologicalClosure.comap F.toLinearMap := by
      apply orbitClosure_le_of_iterates_mem
      · exact (show IsClosed (C.topologicalClosure : Set E) from isClosed_closure).preimage
          F.continuous
      · intro n
        change F (((B : ShiftSeq E → ShiftSeq E)^[n]) v) ∈ closure (C : Set E)
        rw [ev]
        exact subset_closure (Submodule.subset_span ⟨n, rfl⟩)
    exact hle hm
  · intro hm
    change w ∈ closure (orbitSpan B v : Set (ShiftSeq E))
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.mp hm (ε / 2) (half_pos hε)
    change a ∈ C at ha
    rw [← image] at ha
    obtain ⟨y, hy, rfl⟩ := ha
    have hdist : ‖w 0 - y 0‖ < ε / 2 := by
      rw [← dist_eq_norm]
      first | exact hd | exact (dist_comm _ _).trans_lt hd
    have hh := control (w - y) (M.sub_mem hw (hsub hy))
    change ‖w - y‖ ≤ 2 * ‖w 0 - y 0‖ at hh
    have d : dist w y < ε := by rw [dist_eq_norm]; linarith
    refine ⟨y, hy, ?_⟩
    first | exact d | exact (dist_comm _ _).trans_lt d
```
