```lean
open MeasureTheory Set
open scoped ENNReal

theorem trace_flat_moment (a : ℝ) (ha : 0 ≤ a) :
    (∫ x in Icc (-a) a, x^2) = 2*a^3/3 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a), integral_pow]
  norm_num
  <;> ring

theorem trace_penalty_bound (a : ℝ) (ha : 0 ≤ a)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hcap : ν ≤ volume)
    (hm : ν.real univ = 2*a) (h2 : Integrable (fun x : ℝ => x^2) ν) :
    2*a^3/3 + (∫ x, max (x^2-a^2) 0 ∂ν) ≤ ∫ x, x^2 ∂ν := by
  let I := Icc (-a) a
  let d : ℝ → ℝ := I.indicator (fun x => a^2-x^2)
  have hI : MeasurableSet I := measurableSet_Icc
  have hdint : Integrable d volume := by
    apply (integrable_indicator_iff hI).mpr
    exact (by fun_prop : Continuous (fun x : ℝ => a^2-x^2)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hd : ∀ x, d x = max (a^2-x^2) 0 := by
    intro x
    by_cases h : x ∈ I
    · have h' : -a ≤ x ∧ x ≤ a := h
      rw [show d x = a^2-x^2 from indicator_of_mem h _, max_eq_left]
      nlinarith [mul_nonneg (show 0 ≤ a+x by linarith) (show 0 ≤ a-x by linarith)]
    · rw [show d x = 0 from indicator_of_notMem h _, max_eq_right]
      change ¬ (-a ≤ x ∧ x ≤ a) at h
      rcases lt_or_ge x (-a) with h₁ | h₁
      · nlinarith [mul_nonneg (show 0 ≤ -x-a by linarith) (show 0 ≤ -x+a by linarith)]
      · have hx : a < x := lt_of_not_ge (fun hx => h ⟨h₁,hx⟩)
        nlinarith [mul_nonneg (show 0 ≤ x-a by linarith) (show 0 ≤ x+a by linarith)]
  have hv : (∫ x, d x) = 4*a^3/3 := by
    rw [show (∫ x, d x) = ∫ x in I, a^2-x^2 from integral_indicator hI]
    change (∫ x in Icc (-a) a, a^2-x^2) = _
    have hc : IntegrableOn (fun _ : ℝ => a^2) (Icc (-a) a) volume :=
      integrableOn_const (by simp [Real.volume_Icc])
    have hs : IntegrableOn (fun x : ℝ => x^2) (Icc (-a) a) volume :=
      (by fun_prop : Continuous (fun x : ℝ => x^2)).continuousOn.integrableOn_compact isCompact_Icc
    rw [integral_sub hc hs, trace_flat_moment a ha, integral_const, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ a - -a),
      smul_eq_mul]
    ring
  have hle : (∫ x, d x ∂ν) ≤ 4*a^3/3 := by
    rw [← hv]
    exact integral_mono_measure hcap
      (Filter.Eventually.of_forall fun x => (hd x).symm ▸ le_max_right _ _) hdint
  have hpen : (fun x : ℝ => max (x^2-a^2) 0) = fun x => (x^2-a^2) + d x := by
    funext x
    rw [hd]
    rcases le_total (x^2) (a^2) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  have hsub : Integrable (fun x : ℝ => x^2-a^2) ν := h2.sub (integrable_const (a^2))
  rw [hpen, integral_add hsub (hdint.mono_measure hcap),
    integral_sub h2 (integrable_const (a^2)), integral_const, hm, smul_eq_mul]
  linarith

theorem trace_uniform_of_moment_le (a : ℝ) (ha : 0 ≤ a)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hcap : ν ≤ volume)
    (hm : ν.real univ = 2*a) (h2 : Integrable (fun x : ℝ => x^2) ν)
    (hsmall : (∫ x, x^2 ∂ν) ≤ 2*a^3/3) :
    ν = volume.restrict (Icc (-a) a) := by
  have hp := trace_penalty_bound a ha ν hcap hm h2
  have hz : (∫ x, max (x^2-a^2) 0 ∂ν) = 0 :=
    le_antisymm (by linarith only [hp, hsmall]) (integral_nonneg fun x => le_max_right _ _)
  have hi : Integrable (fun x : ℝ => max (x^2-a^2) 0) ν := by
    apply h2.mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by nlinarith [sq_nonneg a]) (sq_nonneg x)
  have haz := (integral_eq_zero_iff_of_nonneg (fun x : ℝ => le_max_right (x^2-a^2) 0) hi).mp hz
  have hsupp : ∀ᵐ x ∂ν, x ∈ Icc (-a) a := by
    filter_upwards [haz] with x hx
    change max (x^2-a^2) 0 = 0 at hx
    have hs : x^2 ≤ a^2 := by linarith [le_max_left (x^2-a^2) 0]
    exact abs_le.mp (by simpa only [abs_of_nonneg ha] using (sq_le_sq.mp hs))
  apply Measure.eq_of_le_of_measure_univ_eq
  · calc
      ν = ν.restrict (Icc (-a) a) := (Measure.restrict_eq_self_of_ae_mem hsupp).symm
      _ ≤ _ := Measure.restrict_mono Subset.rfl hcap
  · rw [Measure.restrict_apply_univ, Real.volume_Icc, show a - -a = 2*a by ring, ← hm]
    exact (ENNReal.ofReal_toReal (measure_ne_top ν univ)).symm

theorem trace_all_marginals {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X Y : Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (a : ℝ) (ha : 0 ≤ a)
    (hm : μ.real univ = 2*a)
    (hcap : ∀ c s : ℝ, c^2+s^2=1 → μ.map (fun z => c*X z + s*Y z) ≤ volume)
    (hr : Integrable (fun z => X z ^ 2 + Y z ^ 2) μ)
    (hE : (∫ z, X z ^ 2 + Y z ^ 2 ∂μ) ≤ 4*a^3/3)
    (c s : ℝ) (hu : c^2+s^2=1) :
    μ.map (fun z => c*X z + s*Y z) = volume.restrict (Icc (-a) a) := by
  let F (p q : ℝ) (z : Ω) := p*X z + q*Y z
  have hF (p q : ℝ) : Measurable (F p q) :=
    (measurable_const.mul hX).add (measurable_const.mul hY)
  have rot (p q : ℝ) (h : p^2+q^2=1) (z : Ω) :
      (F p q z)^2 + (F (-q) p z)^2 = X z ^ 2 + Y z ^ 2 := by
    calc
      _ = (p^2+q^2)*(X z ^ 2 + Y z ^ 2) := by dsimp [F]; ring
      _ = _ := by rw [h, one_mul]
  have hi (p q : ℝ) (h : p^2+q^2=1) : Integrable (fun z => (F p q z)^2) μ := by
    apply hr.mono' (by dsimp [F]; fun_prop)
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    linarith only [rot p q h z, sq_nonneg (F (-q) p z)]
  have hj (p q : ℝ) (h : p^2+q^2=1) :
      Integrable (fun x : ℝ => x^2) (μ.map (F p q)) :=
    (integrable_map_measure (by fun_prop) (hF p q).aemeasurable).2 (hi p q h)
  have hm' (p q : ℝ) : (μ.map (F p q)).real univ = 2*a := by
    simpa [Measure.real, Measure.map_apply (hF p q)] using hm
  have he (p q : ℝ) :
      (∫ x, x^2 ∂μ.map (F p q)) = ∫ z, (F p q z)^2 ∂μ :=
    integral_map (hF p q).aemeasurable (by fun_prop)
  have hv : (-s)^2+c^2=1 := by nlinarith only [hu]
  have hp := trace_penalty_bound a ha (μ.map (F (-s) c)) (hcap _ _ hv)
    (hm' _ _) (hj _ _ hv)
  have hpos : 0 ≤ ∫ x, max (x^2-a^2) 0 ∂μ.map (F (-s) c) :=
    integral_nonneg fun _ => le_max_right _ _
  rw [he] at hp
  have hsum : (∫ z, (F c s z)^2 ∂μ) + (∫ z, (F (-s) c z)^2 ∂μ) ≤ 4*a^3/3 := by
    rw [← integral_add (hi _ _ hu) (hi _ _ hv)]
    simpa only [rot c s hu] using hE
  apply trace_uniform_of_moment_le a ha (μ.map (F c s)) (hcap _ _ hu) (hm' _ _) (hj _ _ hu)
  rw [he]
  linarith only [hsum, hp, hpos]

theorem trace_tomography {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : μ univ = ν univ)
    (h : ∀ u : E, ‖u‖ = 1 →
      μ.map (fun x => inner ℝ x u) = ν.map (fun x => inner ℝ x u)) : μ = ν := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, charFun_apply]
  by_cases ht : t = 0
  · subst t
    simp [Measure.real, hm]
  let u := ‖t‖⁻¹ • t
  have hn : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hn]
  let π₁ : E → ℝ := fun x => inner ℝ x u
  let f : ℝ → ℂ := fun y => Complex.exp ((↑(‖t‖ * y) : ℂ) * Complex.I)
  have he (x : E) : ‖t‖ * π₁ x = inner ℝ x t := by
    simp [π₁, u, inner_smul_right, hn]
  have hi (η : Measure E) : (∫ y, f y ∂η.map π₁) =
      ∫ x, Complex.exp ((↑(inner ℝ x t) : ℂ) * Complex.I) ∂η := by
    rw [integral_map (by dsimp [π₁]; fun_prop) (by dsimp [f]; fun_prop)]
    simp only [f, he]
  exact (hi μ).symm.trans ((congrArg (fun η : Measure ℝ => ∫ y, f y ∂η) (h u hu)).trans (hi ν))
```
