```lean
open Filter Topology

theorem compact_escape_norm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : H →L[ℂ] H) (hK : IsCompactOperator K) (u : ℕ → H)
    (R : ℝ) (hR : ∀ n, ‖u n‖ ≤ R)
    (hw : ∀ y : H, Tendsto (fun n => inner ℂ y (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖K (u n)‖) atTop (𝓝 0) := by
  obtain ⟨S, hS, hKS⟩ := hK.image_closedBall_subset_compact R
  have hmem (n : ℕ) : K (u n) ∈ S :=
    hKS ⟨u n, by simpa [Metric.mem_closedBall] using hR n, rfl⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra! hbad
  choose i hi hd using hbad
  have hi' : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  obtain ⟨y, _, φ, hφ, hlim⟩ := hS.tendsto_subseq (fun n => hmem (i n))
  have hl : Tendsto (fun n => K (u (i (φ n)))) atTop (𝓝 y) := hlim
  have wc := (hw (ContinuousLinearMap.adjoint K y)).comp (hi'.comp hφ.tendsto_atTop)
  have wz : Tendsto (fun n => inner ℂ y (K (u (i (φ n))))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ContinuousLinearMap.adjoint_inner_left] using wc
  have hc : Continuous (fun z : H => inner ℂ y z) := by fun_prop
  have hyy : inner ℂ y y = 0 := tendsto_nhds_unique (hc.continuousAt.tendsto.comp hl) wz
  have hy : y = 0 := inner_self_eq_zero.mp hyy
  have hle : ε ≤ ‖y‖ := le_of_tendsto' hl.norm (fun n => by
    simpa [Real.dist_eq] using hd (φ n))
  simpa [hy, hε.not_ge] using hle

theorem commutant_norm_le_of_escape
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (D : ℕ → H →L[ℂ] H) (B K : H →L[ℂ] H)
    (hBD : ∀ n, Commute B (D n)) {r : ℝ} (hr : 0 < r)
    (hD : ∀ x : H, Tendsto (fun n => ‖D n x‖) atTop (𝓝 (r * ‖x‖)))
    (hK : ∀ x : H, Tendsto (fun n => ‖K (D n x)‖) atTop (𝓝 0)) :
    ‖B‖ ≤ ‖B - K‖ := by
  apply B.opNorm_le_bound (norm_nonneg _)
  intro x
  have hR : Tendsto (fun n => ‖B - K‖ * ‖D n x‖ + ‖K (D n x)‖)
      atTop (𝓝 (‖B - K‖ * (r * ‖x‖) + 0)) :=
    (tendsto_const_nhds.mul (hD x)).add (hK x)
  have hle (n : ℕ) :
      ‖D n (B x)‖ ≤ ‖B - K‖ * ‖D n x‖ + ‖K (D n x)‖ := by
    have hc : B (D n x) = D n (B x) :=
      congrArg (fun L : H →L[ℂ] H => L x) (hBD n).eq
    calc
      ‖D n (B x)‖ = ‖(B - K) (D n x) + K (D n x)‖ := by
        rw [← hc, sub_apply, sub_add_cancel]
      _ ≤ ‖(B - K) (D n x)‖ + ‖K (D n x)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add ((B - K).le_opNorm _) le_rfl
  have h := le_of_tendsto_of_tendsto' (hD (B x)) hR hle
  by_contra! hbad
  nlinarith only [h, mul_pos hr (sub_pos.mpr hbad)]
```
