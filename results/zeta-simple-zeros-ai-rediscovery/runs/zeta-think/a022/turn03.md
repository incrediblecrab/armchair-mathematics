```lean
namespace LittlewoodFactorization

open Filter Set Topology

/-- A single analytic logarithm for the zero-free remainder on a compact
convex rectangle. The exponential identity holds as a germ even on the
boundary, so the same logarithm can be differentiated on all four edges. -/
theorem logarithm_on_convex_compact {K : Set ℂ} (hK : IsCompact K)
    (hconv : Convex ℝ K) {c : ℂ} (hc : c ∈ K) {u : ℂ → ℂ}
    (hu : AnalyticOnNhd ℂ u K) (hne : ∀ z ∈ K, u z ≠ 0) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L K ∧
      ∀ z ∈ K, (fun w => Complex.exp (L w)) =ᶠ[𝓝 z] u := by
  have hcont : ContinuousOn u K := fun z hz => (hu z hz).continuousAt.continuousWithinAt
  obtain ⟨p, hp, hpmin⟩ := hK.exists_isMinOn ⟨c, hc⟩ hcont.norm
  have hp₀ : 0 < ‖u p‖ := norm_pos_iff.mpr (hne p hp)
  obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hcont) ‖u p‖ hp₀
  have hrad : Continuous (fun z : ℂ => ‖z - c‖) := (continuous_id.sub continuous_const).norm
  obtain ⟨b, _, hbmax⟩ := hK.exists_isMaxOn ⟨c, hc⟩ hrad.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt (‖b - c‖ / δ)
  have hn₀ : 0 < (n : ℝ) := (div_nonneg (norm_nonneg _) hδ.le).trans_lt hn
  have hlarge : ‖b - c‖ < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
  let t (j : ℕ) : ℝ := (j : ℝ) / n
  let X (j : ℕ) (z : ℂ) : ℂ := c + (t j : ℂ) * (z - c)
  have hmem (j : ℕ) (hj : j ≤ n) (z : ℂ) (hz : z ∈ K) : X j z ∈ K := by
    have ht₀ : 0 ≤ t j := div_nonneg (Nat.cast_nonneg _) hn₀.le
    have ht₁ : t j ≤ 1 := (div_le_one hn₀).mpr (by exact_mod_cast hj)
    have hid : X j z = (1 - t j) • c + t j • z := by
      simp only [Algebra.smul_def]
      change c + (t j : ℂ) * (z - c) = ((1 - t j : ℝ) : ℂ) * c + (t j : ℂ) * z
      push_cast
      ring
    rw [hid]
    exact hconv hc hz (sub_nonneg.mpr ht₁) ht₀ (sub_add_cancel _ _)
  have hXa (j : ℕ) (z : ℂ) : AnalyticAt ℂ (X j) z := by
    have h₁ : AnalyticAt ℂ (fun _ : ℂ => c) z := analyticAt_const
    have h₂ : AnalyticAt ℂ (fun _ : ℂ => (t j : ℂ)) z := analyticAt_const
    exact h₁.add (h₂.mul (analyticAt_id.sub h₁))
  have hUa (j : ℕ) (hj : j ≤ n) (z : ℂ) (hz : z ∈ K) :
      AnalyticAt ℂ (fun w => u (X j w)) z := by
    change AnalyticAt ℂ (u ∘ X j) z
    apply AnalyticAt.comp
    · exact hu _ (hmem j hj z hz)
    · exact hXa j z
  have hav (j : ℕ) (hj : j ≤ n) (z : ℂ) (hz : z ∈ K) :
      ∀ᶠ w in 𝓝 z, u (X j w) ≠ 0 := by
    have hv : {v : ℂ | v ≠ 0} ∈ 𝓝 (u (X j z)) :=
      isClosed_singleton.isOpen_compl.mem_nhds (hne _ (hmem j hj z hz))
    exact (hUa j hj z hz).continuousAt.tendsto.eventually hv
  have hd (j : ℕ) (z : ℂ) (hz : z ∈ K) : dist (X (j+1) z) (X j z) < δ := by
    have he : X (j+1) z - X j z = ((1 / (n : ℝ) : ℝ) : ℂ) * (z-c) := by
      dsimp [X, t]
      push_cast
      ring
    have hnorm : ‖((1 / (n : ℝ) : ℝ) : ℂ)‖ = 1 / (n : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [dist_eq_norm, he, norm_mul, hnorm]
    calc
      _ = ‖z-c‖ / (n : ℝ) := by ring
      _ < δ := (div_lt_iff₀ hn₀).mpr (by
        have hle : ‖z-c‖ ≤ ‖b-c‖ := hbmax hz
        linarith)
  let step (j : ℕ) (z : ℂ) := Complex.log (u (X (j+1) z) / u (X j z))
  have hstep (j : ℕ) (hj : j < n) (z : ℂ) (hz : z ∈ K) :
      AnalyticAt ℂ (step j) z := by
    have hx₀ := hmem j hj.le z hz
    have hx₁ := hmem (j+1) hj z hz
    have h₀ := hne _ hx₀
    have hdist : dist (u (X (j+1) z)) (u (X j z)) < ‖u p‖ := by
      have hh := hd j z hz
      apply hnear <;> assumption
    let v := u (X (j+1) z) / u (X j z)
    have hdiff : v - 1 = (u (X (j+1) z) - u (X j z)) / u (X j z) := by
      dsimp [v]
      field_simp [h₀]
    have hv : ‖v-1‖ < 1 := by
      rw [hdiff, norm_div]
      apply (div_lt_one (norm_pos_iff.mpr h₀)).mpr
      rw [← dist_eq_norm]
      exact hdist.trans_le (hpmin hx₀)
    have habs : |(v-1).re| < 1 := (Complex.abs_re_le_norm _).trans_lt hv
    have hre := (abs_lt.mp habs).1
    simp only [Complex.sub_re, Complex.one_re] at hre
    have hsl : v ∈ Complex.slitPlane := Or.inl (by linarith)
    have hlog : AnalyticAt ℂ Complex.log v := by
      first
      | exact Complex.analyticAt_log hsl
      | apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
        filter_upwards [Complex.isOpen_slitPlane.mem_nhds hsl] with y hy
        exact (Complex.hasDerivAt_log hy).differentiableAt
    change AnalyticAt ℂ (Complex.log ∘ (fun w => u (X (j+1) w) / u (X j w))) z
    apply AnalyticAt.comp
    · exact hlog
    · exact (hUa (j+1) hj z hz).div (hUa j hj.le z hz) h₀
  let L (k : ℕ) (w : ℂ) := Complex.log (u c) + ∑ j ∈ Finset.range k, step j w
  have hind (k : ℕ) (hk : k ≤ n) : ∀ z ∈ K, AnalyticAt ℂ (L k) z ∧
      ∀ᶠ w in 𝓝 z, Complex.exp (L k w) = u (X k w) := by
    induction k with
    | zero =>
      intro z _
      constructor
      · simpa [L] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => Complex.log (u c)) z)
      · exact Filter.Eventually.of_forall (fun w => by simp [L, X, t, Complex.exp_log (hne c hc)])
    | succ k ih =>
      intro z hz
      have hk' : k ≤ n := by omega
      obtain ⟨ha, he⟩ := ih hk' z hz
      have heq : L (k+1) = fun w => L k w + step k w := by
        funext w
        simp only [L, Finset.sum_range_succ, add_assoc]
      rw [heq]
      refine ⟨ha.add (hstep k hk z hz), ?_⟩
      filter_upwards [he, hav k hk' z hz, hav (k+1) hk z hz] with w hw h₀ h₁
      change Complex.exp (L k w + step k w) = u (X (k+1) w)
      rw [Complex.exp_add, hw, step, Complex.exp_log (div_ne_zero h₁ h₀)]
      field_simp [h₀]
  refine ⟨L n, fun z hz => (hind n le_rfl z hz).1, ?_⟩
  intro z hz
  filter_upwards [(hind n le_rfl z hz).2] with w hw
  have hw' : X n w = w := by simp [X, t, hn₀.ne']
  simpa only [hw'] using hw

end LittlewoodFactorization
```
