```lean
open Filter Topology in
theorem invariant_of_asymptotic_intertwiners_with_escape_gap
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)]
    (T : H →L[ℂ] H) (A : (n : ℕ) → E n →L[ℂ] H)
    (S : (n : ℕ) → E n →L[ℂ] E n)
    (L : ℝ) (hS : ∀ n, ‖S n‖ ≤ L)
    (herr : Tendsto (fun n => ‖(A n).comp (S n) - T.comp (A n)‖) atTop (𝓝 0))
    (u : (n : ℕ) → E n) (hu : ∀ n, ‖u n‖ ≤ 1)
    (z : H) (hz : z ≠ 0) (hanchor : Tendsto (fun n => A n (u n)) atTop (𝓝 z))
    (a : H) (r : ℝ) (hr : 0 < r)
    (hgap : ∀ n (w : E n), ‖w‖ ≤ (n : ℝ) → r ≤ ‖A n w - a‖) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  let D : Submodule ℂ H :=
    { carrier := {y | ∃ (w : (n : ℕ) → E n) (C : ℝ),
          (∀ n, ‖w n‖ ≤ C) ∧ Tendsto (fun n => A n (w n)) atTop (𝓝 y)}
      zero_mem' := by
        refine ⟨fun _ => 0, 0, fun n => by simp, ?_⟩
        simpa only [map_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : H)) atTop (𝓝 0))
      add_mem' := by
        rintro x y ⟨v, B, hv, hx⟩ ⟨w, C, hw, hy⟩
        refine ⟨fun n => v n + w n, B + C, fun n => ?_, ?_⟩
        · exact (norm_add_le _ _).trans (add_le_add (hv n) (hw n))
        · simpa only [map_add] using hx.add hy
      smul_mem' := by
        rintro c y ⟨w, C, hw, hy⟩
        refine ⟨fun n => c • w n, ‖c‖ * C, fun n => ?_, ?_⟩
        · rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hw n) (norm_nonneg _)
        · simpa only [map_smul] using
            (show Tendsto (fun _ : ℕ => c) atTop (𝓝 c) from tendsto_const_nhds).smul hy }
  have hTD (y : H) (hy : y ∈ D) : T y ∈ D := by
    obtain ⟨w, C, hw, hlim⟩ := hy
    refine ⟨fun n => S n (w n), L * C, fun n => ?_, ?_⟩
    · exact ((S n).le_opNorm _).trans
        (mul_le_mul (hS n) (hw n) (norm_nonneg _) ((norm_nonneg _).trans (hS n)))
    · have hbound (n : ℕ) : ‖A n (S n (w n)) - T (A n (w n))‖ ≤
            ‖(A n).comp (S n) - T.comp (A n)‖ * C :=
        (((A n).comp (S n) - T.comp (A n)).le_opNorm (w n)).trans
          (mul_le_mul_of_nonneg_left (hw n) (norm_nonneg _))
      have hzero : Tendsto (fun n => ‖(A n).comp (S n) - T.comp (A n)‖ * C)
          atTop (𝓝 0) := by
        simpa only [zero_mul] using herr.mul
          (show Tendsto (fun _ : ℕ => C) atTop (𝓝 C) from tendsto_const_nhds)
      have hd : Tendsto (fun n => A n (S n (w n)) - T (A n (w n)))
          atTop (𝓝 0) := by
        apply Metric.tendsto_nhds.mpr
        intro ε hε
        filter_upwards [hzero.eventually (gt_mem_nhds hε)] with n hn
        simpa only [dist_zero_right] using (hbound n).trans_lt hn
      have ht : Tendsto (fun n => T (A n (w n))) atTop (𝓝 (T y)) :=
        (T.continuous.tendsto y).comp hlim
      simpa using hd.add ht
  have hsep : (D : Set H) ⊆ {y : H | r ≤ ‖y - a‖} := by
    intro y hy
    obtain ⟨w, C, hw, hlim⟩ := hy
    have hc : Continuous (fun x : H => ‖x - a‖) := (continuous_id.sub continuous_const).norm
    change r ≤ ‖y - a‖
    apply ge_of_tendsto ((hc.tendsto y).comp hlim)
    obtain ⟨N, hN⟩ := exists_nat_ge C
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact hgap n (w n) ((hw n).trans (hN.trans hcast))
  have hc : IsClosed (D.topologicalClosure : Set H) := isClosed_closure
  refine ⟨D.topologicalClosure, hc, ?_, ?_, ?_⟩
  · intro heq
    have hzD : z ∈ (D : Set H) := ⟨u, 1, hu, hanchor⟩
    have hm : z ∈ D.topologicalClosure := subset_closure hzD
    rw [heq] at hm
    exact hz (by simpa using hm)
  · intro heq
    have hm : a ∈ D.topologicalClosure := by rw [heq]; trivial
    have hclosed : IsClosed {y : H | r ≤ ‖y - a‖} :=
      isClosed_le continuous_const (by fun_prop)
    have h : r ≤ ‖a - a‖ := closure_minimal hsep hclosed hm
    exact hr.not_ge (by simpa using h)
  · intro x hx
    have hs : (D : Set H) ⊆ T ⁻¹' (D.topologicalClosure : Set H) := by
      intro y hy
      exact subset_closure (show T y ∈ (D : Set H) from hTD y hy)
    exact closure_minimal hs (hc.preimage T.continuous) hx
```
