```lean
open Filter InnerProductSpace
open scoped Topology

theorem mertensGram_realizer_of_bounded
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (v u : ℕ → H) (y : ℕ → ℝ)
    (hspan : ∀ n, ∃ c : ℕ → ℝ, u n = ∑ j ∈ Finset.range n, c j • v j)
    (hmom : ∀ n j, j < n → inner ℝ (v j) (u n) = y j)
    {B : ℝ} (hB : ∀ n, ‖u n‖ ^ 2 ≤ B) :
    ∃ g : H, (∀ j, inner ℝ (v j) g = y j) ∧
      Tendsto u atTop (𝓝 g) ∧ ‖g‖ ^ 2 = ⨆ n, ‖u n‖ ^ 2 := by
  have hcross (n m : ℕ) (hnm : n ≤ m) :
      inner ℝ (u n) (u m) = ‖u n‖ ^ 2 := by
    obtain ⟨c, hc⟩ := hspan n
    have expand (w : H) :
        inner ℝ (u n) w = ∑ j ∈ Finset.range n, c j * inner ℝ (v j) w := by
      rw [hc, sum_inner]
      simp only [real_inner_smul_left]
    calc
      _ = ∑ j ∈ Finset.range n, c j * inner ℝ (v j) (u m) := expand _
      _ = ∑ j ∈ Finset.range n, c j * inner ℝ (v j) (u n) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjn := Finset.mem_range.mp hj
        rw [hmom m j (lt_of_lt_of_le hjn hnm), hmom n j hjn]
      _ = inner ℝ (u n) (u n) := (expand _).symm
      _ = _ := real_inner_self_eq_norm_sq _
  have hdist (n m : ℕ) (hnm : n ≤ m) :
      ‖u n - u m‖ ^ 2 = ‖u m‖ ^ 2 - ‖u n‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℝ)]
    change ‖u n‖ ^ 2 - 2 * inner ℝ (u n) (u m) + ‖u m‖ ^ 2 = _
    rw [hcross n m hnm]
    ring
  have hmono : Monotone (fun n => ‖u n‖ ^ 2) := by
    intro n m hnm
    linarith only [hdist n m hnm, sq_nonneg ‖u n - u m‖]
  have hb : BddAbove (Set.range (fun n => ‖u n‖ ^ 2)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hB n
  let S := ⨆ n, ‖u n‖ ^ 2
  have hlim : Tendsto (fun n => ‖u n‖ ^ 2) atTop (𝓝 S) := by
    first | exact tendsto_atTop_ciSup hmono hb | exact?
  have hC : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε ^ 2) (sq_pos_of_pos hε)
    have hordered (n m : ℕ) (hn : N ≤ n) (hnm : n ≤ m) : dist (u n) (u m) < ε := by
      have h := hN n hn
      rw [Real.dist_eq] at h
      have hlo := (abs_lt.mp h).1
      have hhi : ‖u m‖ ^ 2 ≤ S := le_ciSup hb m
      rw [dist_eq_norm]
      apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
      linarith only [hdist n m hnm, hlo, hhi]
    refine ⟨N, ?_⟩
    intro n hn m hm
    rcases le_total n m with h | h
    · exact hordered n m hn h
    · rw [dist_comm]
      exact hordered m n hm h
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨g, ?_, hg, tendsto_nhds_unique (hg.norm.pow 2) hlim⟩
  intro j
  have hleft : Tendsto (fun n => inner ℝ (v j) (u n)) atTop (𝓝 (inner ℝ (v j) g)) :=
    tendsto_const_nhds.inner hg
  have he : (fun n => inner ℝ (v j) (u n)) =ᶠ[atTop] fun _ => y j := by
    filter_upwards [eventually_ge_atTop (j + 1)] with n hn
    exact hmom n j (by omega)
  exact tendsto_nhds_unique hleft (tendsto_const_nhds.congr' he.symm)

#check Polynomial.toContinuousMapOn
#check polynomialFunctions
#check polynomialFunctions_closure_eq_top
#check exists_polynomial_near_continuousMap
#check MeasureTheory.Measure.ext_of_forall_integral_eq_of_IsFiniteMeasure
```
