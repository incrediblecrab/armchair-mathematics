```lean
open Set Filter MeasureTheory
open scoped Topology

/-- If a trial loses all its kinetic energy at `T` while its energy times
dissipation tends to `L`, the energy balance determines its collapse rate. -/
theorem necessary_terminal_rate_of_concentrating_energy
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : AdmissibleForce f) {ν T L : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {E D : ℝ → ℝ} (hET : E T = 0)
    (hc : ContinuousWithinAt E (Iic T) T)
    (hn : ∀ t ∈ Ioo 0 T, 0 ≤ E t)
    (hd : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ E t)
    (hED : Tendsto (fun t => E t * D t) (𝓝[<] T) (𝓝 L))
    (hbal : ∀ t ∈ Ioo 0 T,
      |deriv E t + 2 * ν * D t| ≤
        2 * (eLpNorm (fun x => f x t) 2).toReal * Real.sqrt (E t)) :
    Tendsto (fun t => E t ^ 2 / (T - t)) (𝓝[<] T) (𝓝 (4 * ν * L)) := by
  obtain ⟨C, hC⟩ := hf.decay 0 3
  let c : ℝ := max C 0
  have hcn : 0 ≤ c := le_max_right _ _
  let W : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ((1 + ‖x‖)^3)⁻¹
  have hWn (x) : 0 ≤ W x := by dsimp [W]; positivity
  have hW : MemLp W 2 := by
    have hcont : Continuous W := by
      have h : Continuous (fun x : EuclideanSpace ℝ (Fin 3) => (1 + ‖x‖)^3) := by
        fun_prop
      exact h.inv₀ (fun x => by dsimp; positivity)
    apply (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2
    have hi : Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
        (1 + ‖x‖) ^ (-(6 : ℝ))) := integrable_one_add_norm (by norm_num)
    refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
    change (1 + ‖x‖) ^ (-(6 : ℝ)) = ‖W x‖^2
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, Real.norm_eq_abs,
      abs_of_nonneg (hWn x)]
    change ((1 + ‖x‖)^6)⁻¹ = (((1 + ‖x‖)^3)⁻¹)^2
    rw [inv_pow, ← pow_mul]
  let A := (eLpNorm (c • W) 2 volume).toReal
  have hforce (t : ℝ) (ht : 0 ≤ t) : (eLpNorm (fun x => f x t) 2).toReal ≤ A := by
    have hm : MapsTo (fun x : EuclideanSpace ℝ (Fin 3) => (x, t)) univ
        (univ ×ˢ Ici 0) := fun x _ => ⟨mem_univ x, ht⟩
    have hcont : Continuous (fun x => f x t) :=
      continuousOn_univ.mp (hf.smooth.continuousOn.comp (by fun_prop) hm)
    have hmajor : ∀ᵐ x ∂volume, ‖f x t‖ ≤ ‖(c • W) x‖ :=
      Filter.Eventually.of_forall fun x => by
        have h₀ : ‖(↿f) (x,t)‖ ≤ C / (1 + ‖x‖ + t) ^ (3 : ℝ) := by
          simpa using hC x t ht
        rw [Real.rpow_ofNat] at h₀
        have hp : (1 + ‖x‖)^3 ≤ (1 + ‖x‖ + t)^3 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 3
        change ‖f x t‖ ≤ ‖c * W x‖
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcn (hWn x))]
        calc
          ‖f x t‖ ≤ C / (1 + ‖x‖ + t)^3 := h₀
          _ ≤ c / (1 + ‖x‖ + t)^3 :=
            div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
          _ ≤ c / (1 + ‖x‖)^3 := div_le_div_of_nonneg_left hcn (by positivity) hp
          _ = c * W x := by simp only [W, div_eq_mul_inv]
    have hg : MemLp (c • W) 2 volume := hW.const_smul c
    apply ENNReal.toReal_mono hg.eLpNorm_lt_top.ne
    first
    | exact eLpNorm_mono_ae (hcont.aestronglyMeasurable (μ := volume)) hmajor
    | exact eLpNorm_mono_ae hg.aestronglyMeasurable hmajor
    | exact eLpNorm_mono_ae hmajor

  let B : ℝ → ℝ := fun s =>
    4 * A * E s * Real.sqrt (E s) + 4 * ν * |E s * D s - L|
  have herr (s : ℝ) (hs : s ∈ Ioo 0 T) :
      |2 * E s * deriv E s + 4 * ν * L| ≤ B s := by
    have hw : |deriv E s + 2 * ν * D s| ≤ 2 * A * Real.sqrt (E s) :=
      (hbal s hs).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hforce s hs.1.le) (by norm_num)) (Real.sqrt_nonneg _))
    have h2E : 0 ≤ 2 * E s := mul_nonneg (by norm_num) (hn s hs)
    have h4ν : 0 ≤ 4 * ν := mul_nonneg (by norm_num) hν.le
    calc
      |2 * E s * deriv E s + 4 * ν * L| =
          |2 * E s * (deriv E s + 2 * ν * D s) +
            4 * ν * (L - E s * D s)| := by congr 1 <;> ring
      _ ≤ |2 * E s * (deriv E s + 2 * ν * D s)| +
            |4 * ν * (L - E s * D s)| := abs_add_le _ _
      _ = 2 * E s * |deriv E s + 2 * ν * D s| +
            4 * ν * |E s * D s - L| := by
        rw [abs_mul (2 * E s) _, abs_mul (4 * ν) _, abs_of_nonneg h2E,
          abs_of_nonneg h4ν, abs_sub_comm L (E s * D s)]
      _ ≤ 2 * E s * (2 * A * Real.sqrt (E s)) +
            4 * ν * |E s * D s - L| :=
        add_le_add (mul_le_mul_of_nonneg_left hw h2E) le_rfl
      _ = B s := by dsimp [B]; ring
  have hsub : Iio T ⊆ Iic T := by
    intro x hx
    change x < T at hx
    change x ≤ T
    exact hx.le
  have hE0 : Tendsto E (𝓝[<] T) (𝓝 0) := by
    simpa only [hET] using (hc.mono hsub).tendsto
  have kA : Tendsto (fun _ : ℝ => 4 * A) (𝓝[<] T) (𝓝 (4 * A)) :=
    tendsto_const_nhds
  have kν : Tendsto (fun _ : ℝ => 4 * ν) (𝓝[<] T) (𝓝 (4 * ν)) :=
    tendsto_const_nhds
  have kL : Tendsto (fun _ : ℝ => L) (𝓝[<] T) (𝓝 L) := tendsto_const_nhds
  have hB : Tendsto B (𝓝[<] T) (𝓝 0) := by
    simpa [B, Function.comp_def] using
      (((kA.mul hE0).mul ((Real.continuous_sqrt.tendsto 0).comp hE0)).add
        (kν.mul (hED.sub kL).abs))
  rw [Metric.tendsto_nhdsWithin_nhds] at hB ⊢
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := hB ε hε
  refine ⟨min δ T, lt_min hδ hT, ?_⟩
  intro t ht hdist
  have htT : t < T := ht
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htT.le), neg_sub] at hdist
  have ht0 : 0 < t := by linarith [hdist.trans_le (min_le_right δ T)]
  let F : ℝ → ℝ := fun s => E s ^ 2
  have hFc : ContinuousOn F (Icc t T) := by
    intro s hs
    by_cases he : s = T
    · subst s
      exact (hc.pow 2).mono (show Icc t T ⊆ Iic T from fun _ hy => hy.2)
    · exact ((hd s ⟨ht0.trans_le hs.1, lt_of_le_of_ne hs.2 he⟩).continuousAt.pow
        2).continuousWithinAt
  have hFd : DifferentiableOn ℝ F (Ioo t T) := fun s hs =>
    ((hd s ⟨ht0.trans hs.1, hs.2⟩).pow 2).differentiableWithinAt
  obtain ⟨s, hs, hsec⟩ := exists_deriv_eq_slope F htT hFc hFd
  have hs' : s ∈ Ioo 0 T := ⟨ht0.trans hs.1, hs.2⟩
  have hneg : 2 * E s * deriv E s = -(E t ^ 2 / (T - t)) := calc
    _ = deriv F s := by
      have hpow : F = E ^ 2 := by
        funext x
        simp [F, Pi.pow_apply]
      rw [hpow]
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((hd s hs').hasDerivAt.pow 2).deriv.symm
    _ = (F T - F t) / (T - t) := hsec
    _ = _ := by simp [F, hET, neg_div]
  have hsd : dist s T < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2.le), neg_sub]
    linarith [hs.1, hdist.trans_le (min_le_left δ T)]
  have hsmall : dist (B s) 0 < ε := by
    first | exact hnear hs.2 hsd | exact hnear s hs.2 hsd
  rw [Real.dist_eq, sub_zero] at hsmall
  rw [Real.dist_eq]
  calc
    |E t ^ 2 / (T - t) - 4 * ν * L| =
        |-(2 * E s * deriv E s + 4 * ν * L)| := by rw [hneg]; congr 1 <;> ring
    _ = |2 * E s * deriv E s + 4 * ν * L| := abs_neg _
    _ ≤ B s := herr s hs'
    _ ≤ |B s| := le_abs_self _
    _ < ε := hsmall
```
