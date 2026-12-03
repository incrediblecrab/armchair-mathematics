```lean
open MeasureTheory Filter Set
open scoped Topology ENNReal

theorem force_zoom_uniform
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : AdmissibleForce f) {T : ℝ} (hT : 0 < T)
    (L : ℝ) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ (c y : EuclideanSpace ℝ (Fin 3)) (s : ℝ), -L ≤ s →
        ‖(r n)^3 • f (c + r n • y) (T + (r n)^2 * s)‖ < ε := by
  obtain ⟨C, hC⟩ := hf.decay 0 0
  have hb (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (ht : 0 ≤ t) :
      ‖f x t‖ ≤ C := by
    change ‖(↿f) (x,t)‖ ≤ C
    simpa using hC x t ht
  have htime : Tendsto (fun n => (r n)^2 * L) atTop (𝓝 0) := by
    simpa using (hr.pow 2).mul_const L
  have hsize : Tendsto (fun n => |(r n)^3| * C) atTop (𝓝 0) := by
    simpa using (hr.pow 3).abs.mul_const C
  intro ε hε
  filter_upwards [htime.eventually_lt_const hT, hsize.eventually_lt_const hε] with n hn hnε
  intro c y s hs
  have ht : 0 ≤ T + (r n)^2 * s := by
    nlinarith only [hn, mul_le_mul_of_nonneg_left hs (sq_nonneg (r n))]
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hb _ _ ht) (abs_nonneg _)).trans_lt hnε

theorem terminal_mass_on_shrinking_sets {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} (hg : Integrable g μ) (hn : ∀ x, 0 ≤ g x)
    (s : ℕ → Set α) (hfin : ∀ n, μ (s n) < ⊤)
    (hvol : Tendsto (fun n => μ.real (s n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in s n, g x ∂μ) atTop (𝓝 0) := by
  let tail (k : ℕ) (x : α) := max (g x - (k : ℝ)) 0
  have hm (k : ℕ) : AEStronglyMeasurable (tail k) μ :=
    (show Continuous (fun u : ℝ => max (u - (k : ℝ)) 0) by fun_prop).comp_aestronglyMeasurable
      hg.aestronglyMeasurable
  have hb (k : ℕ) : ∀ᵐ x ∂μ, ‖tail k x‖ ≤ g x := by
    apply Eventually.of_forall
    intro x
    change ‖max (g x - (k : ℝ)) 0‖ ≤ g x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (Nat.cast_nonneg _)) (hn x)
  have hi (k : ℕ) : Integrable (tail k) μ := hg.mono' (hm k) (hb k)
  have hl (x : α) : Tendsto (fun k => tail k x) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (g x)
    have heq : (fun k => tail k x) =ᶠ[atTop] (fun _ => (0 : ℝ)) := by
      filter_upwards [eventually_ge_atTop N] with k hk
      exact max_eq_right (sub_nonpos.mpr (hN.trans (by exact_mod_cast hk)))
    exact (tendsto_congr' heq).2 tendsto_const_nhds
  have ht : Tendsto (fun k => ∫ x, tail k x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ))
      g hm hg hb (Eventually.of_forall hl)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const (half_pos hε)).exists
  have hv : Tendsto (fun n => μ.real (s n) * (k : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hvol.mul_const (k : ℝ)
  filter_upwards [hv.eventually_lt_const (half_pos hε)] with n hvn
  have hnn : 0 ≤ ∫ x in s n, g x ∂μ := integral_nonneg hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  letI : IsFiniteMeasure (μ.restrict (s n)) := ⟨by simpa using hfin n⟩
  have hc : Integrable (fun _ : α => (k : ℝ)) (μ.restrict (s n)) := integrable_const _
  have hsplit : (∫ x in s n, g x ∂μ) ≤ ∫ x in s n, (k : ℝ) + tail k x ∂μ := by
    apply integral_mono hg.integrableOn (hc.add (hi k).integrableOn)
    intro x
    dsimp [tail]
    linarith only [le_max_left (g x - (k : ℝ)) 0]
  rw [integral_add hc (hi k).integrableOn, setIntegral_const, smul_eq_mul] at hsplit
  have hrest : (∫ x in s n, tail k x ∂μ) ≤ ∫ x, tail k x ∂μ :=
    setIntegral_le_integral (hi k) (Eventually.of_forall fun x => le_max_right _ _)
  linarith only [hsplit, hrest, hk, hvn]
```
