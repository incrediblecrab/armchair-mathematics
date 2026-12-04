```lean
open CircleCascade (X)
open scoped ENNReal

theorem EulerGlobalSol.stopped_transport_length_budget
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) :
    ∃ E : ℝ, ∀ T : ℝ, 0 ≤ T →
      ∀ Φ : X × ℝ → X, Continuous Φ →
      ∀ σ : X → ℝ, Measurable σ → (∀ x, σ x ∈ Icc 0 T) →
      (∀ t ∈ Ioc 0 T, Measure.map (fun x => Φ (x, t))
        (volume.restrict {x : X | t ≤ σ x}) ≤ (volume : Measure X)) →
      (∫⁻ x : X, ENNReal.ofReal
        ((∫ t in (0 : ℝ)..σ x, ‖v (Φ (x, t)) t‖) ^ 2)) ≤
          ENNReal.ofReal (T ^ 2 * E) := by
  classical
  obtain ⟨E, hE⟩ := hs.bounded_energy
  refine ⟨E, ?_⟩
  intro T hT Φ hΦ σ hσ hstop hvol
  let w : X × ℝ → ℝ := fun z => ‖v (Φ z) (max z.2 0)‖
  have hw : Continuous w := by
    have hc : Continuous (fun z : X × ℝ => (Φ z, max z.2 0)) :=
      hΦ.prodMk (continuous_snd.max continuous_const)
    have hv : Continuous (fun z : X × ℝ => v (Φ z) (max z.2 0)) := by
      apply continuousOn_univ.mp
      exact hs.v_smooth.continuousOn.comp hc.continuousOn
        (fun z _ => ⟨mem_univ _, show (0 : ℝ) ≤ max z.2 0 from le_max_right z.2 0⟩)
    exact hv.norm
  let q : X × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (w z ^ 2)
  let alive : Set (X × ℝ) := {z | z.2 ≤ σ z.1}
  let F := alive.indicator q
  have halive : MeasurableSet alive :=
    measurableSet_le measurable_snd (hσ.comp measurable_fst)
  have hF : Measurable F :=
    (ENNReal.continuous_ofReal.comp (hw.pow 2)).measurable.indicator halive

  have row (x : X) :
      (∫⁻ t in Ioc (0 : ℝ) T, F (x, t)) =
        ∫⁻ t in Ioc (0 : ℝ) (σ x), q (x, t) := by
    have hf : (fun t => F (x, t)) =
        (Iic (σ x)).indicator (fun t => q (x, t)) := by
      funext t
      by_cases h : t ≤ σ x <;> simp [F, alive, Set.indicator, h]
    have hi : Iic (σ x) ∩ Ioc (0 : ℝ) T = Ioc 0 (σ x) := by
      ext t
      constructor
      · intro h
        exact ⟨h.2.1, h.1⟩
      · intro h
        exact ⟨h.2, h.1, h.2.trans (hstop x).2⟩
    rw [hf, lintegral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    first | rw [hi] | rw [Set.inter_comm, hi]

  have point (x : X) :
      ENNReal.ofReal ((∫ t in (0 : ℝ)..σ x, ‖v (Φ (x, t)) t‖) ^ 2) ≤
        ENNReal.ofReal T * ∫⁻ t in Ioc (0 : ℝ) T, F (x, t) := by
    have h0 := (hstop x).1
    have ci : Continuous (fun t : ℝ => w (x, t)) :=
      hw.comp (continuous_const.prodMk continuous_id)
    have i₂ : IntervalIntegrable (fun t => w (x, t) ^ 2) volume 0 (σ x) :=
      (ci.pow 2).intervalIntegrable _ _
    have heq : (∫ t in (0 : ℝ)..σ x, ‖v (Φ (x, t)) t‖) =
        ∫ t in (0 : ℝ)..σ x, w (x, t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le h0] at ht
      simp [w, max_eq_left ht.1]
    rw [heq, row x]
    let L := ∫ t in (0 : ℝ)..σ x, w (x, t)
    have hcs : L ^ 2 ≤ σ x * ∫ t in (0 : ℝ)..σ x, w (x, t) ^ 2 := by
      by_cases hz : σ x = 0
      · simp [L, hz]
      have h₁ : IntervalIntegrable
          (fun t => 2 * σ x * L * w (x, t)) volume 0 (σ x) :=
        (continuous_const.mul ci).intervalIntegrable _ _
      have h₂ : IntervalIntegrable
          (fun t => σ x ^ 2 * w (x, t) ^ 2) volume 0 (σ x) :=
        (continuous_const.mul (ci.pow 2)).intervalIntegrable _ _
      have h₃ : IntervalIntegrable (fun _ : ℝ => L ^ 2) volume 0 (σ x) :=
        intervalIntegrable_const
      have H : (∫ t in (0 : ℝ)..σ x, 2 * σ x * L * w (x, t)) ≤
          ∫ t in (0 : ℝ)..σ x, σ x ^ 2 * w (x, t) ^ 2 + L ^ 2 := by
        apply intervalIntegral.integral_mono_on h0 h₁ (h₂.add h₃)
        intro t _
        nlinarith only [sq_nonneg (σ x * w (x, t) - L)]
      rw [intervalIntegral.integral_add h₂ h₃] at H
      simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul] at H
      change 2 * σ x * L * L ≤
        σ x ^ 2 * (∫ t in (0 : ℝ)..σ x, w (x, t) ^ 2) + σ x * L ^ 2 at H
      apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne h0 (Ne.symm hz))).mp
      nlinarith only [H]
    have hn : 0 ≤ ∫ t in (0 : ℝ)..σ x, w (x, t) ^ 2 :=
      intervalIntegral.integral_nonneg h0 (fun t _ => sq_nonneg _)
    calc
      _ ≤ ENNReal.ofReal (T * ∫ t in (0 : ℝ)..σ x, w (x, t) ^ 2) :=
        ENNReal.ofReal_le_ofReal
          (hcs.trans (mul_le_mul_of_nonneg_right (hstop x).2 hn))
      _ = _ := by
        rw [ENNReal.ofReal_mul hT, intervalIntegral.integral_of_le h0,
          ofReal_integral_eq_lintegral_ofReal i₂.1
            (Filter.Eventually.of_forall (fun t => sq_nonneg _))]

  have col (t : ℝ) (ht : t ∈ Ioc 0 T) :
      (∫⁻ x : X, F (x, t)) ≤ ENNReal.ofReal E := by
    have hc : Continuous (fun x : X => (x, t)) := continuous_id.prodMk continuous_const
    have hv : Continuous (fun x : X => v x t) := by
      apply continuousOn_univ.mp
      exact hs.v_smooth.continuousOn.comp hc.continuousOn
        (fun _ _ => ⟨mem_univ _, ht.1.le⟩)
    have hi : Integrable (fun x : X => ‖v x t‖ ^ 2) :=
      (memLp_two_iff_integrable_sq hv.norm.aestronglyMeasurable).1
        (hs.square_integrable t ht.1.le)
    let f := fun y : X => ENNReal.ofReal (‖v y t‖ ^ 2)
    let k := fun x : X => Φ (x, t)
    let S : Set X := {x | t ≤ σ x}
    have hf : Measurable f := (ENNReal.continuous_ofReal.comp (hv.norm.pow 2)).measurable
    have hk : Measurable k := (hΦ.comp hc).measurable
    have hS : MeasurableSet S := measurableSet_le measurable_const hσ
    have hind : (fun x => F (x, t)) = S.indicator (fun x => f (k x)) := by
      funext x
      by_cases h : t ≤ σ x <;>
        simp [F, q, alive, S, Set.indicator, f, k, w, h, max_eq_left ht.1.le]
    calc
      _ = ∫⁻ x in S, f (k x) := by rw [hind, lintegral_indicator hS]
      _ = ∫⁻ y, f y ∂Measure.map k (volume.restrict S) := (lintegral_map hf hk).symm
      _ ≤ ∫⁻ y, f y := lintegral_mono' (hvol t ht) (fun _ => le_rfl)
      _ = ENNReal.ofReal (∫ y : X, ‖v y t‖ ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal hi
          (Filter.Eventually.of_forall (fun y => sq_nonneg _))).symm
      _ ≤ ENNReal.ofReal E := ENNReal.ofReal_le_ofReal (hE t ht.1.le).le

  calc
    _ ≤ ∫⁻ x : X, ENNReal.ofReal T * ∫⁻ t in Ioc (0 : ℝ) T, F (x, t) :=
      lintegral_mono point
    _ = ENNReal.ofReal T * ∫⁻ t in Ioc (0 : ℝ) T, ∫⁻ x : X, F (x, t) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      exact lintegral_lintegral_swap hF.aemeasurable
    _ ≤ ENNReal.ofReal T * ∫⁻ _t in Ioc (0 : ℝ) T, ENNReal.ofReal E := by
      refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ ENNReal.ofReal T from bot_le)
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume)
        (s := Ioc (0 : ℝ) T) measurableSet_Ioc] with t ht
      exact col t ht
    _ = ENNReal.ofReal (T ^ 2 * E) := by
      rw [ENNReal.ofReal_mul (sq_nonneg T), pow_two, ENNReal.ofReal_mul hT]
      simp [Real.volume_Ioc, mul_comm, mul_left_comm, mul_assoc]
```
