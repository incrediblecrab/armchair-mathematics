```lean
theorem disk_series_differentiableAt
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (u : ℕ → E) (r : NNReal) (C : ℝ)
    (hu : ∀ n : ℕ, ‖u n‖ * (r : ℝ) ^ n ≤ C)
    (c z : ℂ) (hz : ‖z - c‖ < (r : ℝ)) :
    DifferentiableAt ℂ (fun w : ℂ => ∑' n : ℕ, (w - c) ^ n • u n) z := by
  let p : FormalMultilinearSeries ℂ ℂ E :=
    fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (u n)
  have hrad : (r : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_bound C
    intro n
    simpa only [p, ContinuousMultilinearMap.norm_mkPiRing] using hu n
  have hr : 0 < (r : ℝ) := (norm_nonneg _).trans_lt hz
  have hdist : edist (z - c) (0 : ℂ) < (r : ENNReal) := by
    simpa only [edist_dist, dist_zero_right, ENNReal.coe_nnreal_eq] using
      (ENNReal.ofReal_lt_ofReal_iff hr).mpr hz
  have hm := hdist.trans_le hrad
  have hp := p.hasFPowerSeriesOnBall ((zero_le _).trans_lt hm)
  have ha := hp.analyticAt_of_mem (Metric.mem_eball.mpr hm)
  have hsum (d : ℂ) : p.sum d = ∑' n : ℕ, d ^ n • u n := by
    simp [FormalMultilinearSeries.sum, p, ContinuousMultilinearMap.mkPiRing_apply]
  have hsub : DifferentiableAt ℂ (fun w : ℂ => w - c) z := by fun_prop
  simpa only [Function.comp_def, hsum] using ha.differentiableAt.comp z hsub

theorem disk_preimage_series_differentiableAt
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (v : ℕ → E) (r : NNReal) (C : ℝ)
    (hv : ∀ n : ℕ, ‖v n‖ * (r : ℝ) ^ n ≤ C)
    (c z : ℂ) (hz : ‖z - c‖ < (r : ℝ)) :
    DifferentiableAt ℂ (fun w : ℂ => ∑' n : ℕ, (w - c) ^ n • v (n + 1)) z := by
  apply disk_series_differentiableAt (fun n => v (n + 1)) r (C / (r : ℝ)) _ c z hz
  intro n
  apply (le_div_iff₀ ((norm_nonneg _).trans_lt hz)).mpr
  simpa only [mul_assoc, ← pow_succ] using hv (n + 1)
```
