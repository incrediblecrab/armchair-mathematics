```lean
theorem annularProbe_mass {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] (q : X → ℝ) (hq : Measurable q)
    (hq₀ : ∀ x, 0 ≤ q x)
    (hdisc : ∀ t ∈ Icc (0 : ℝ) 1, ν {x | q x ≤ t} = ENNReal.ofReal t)
    {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) :
    let S := {p : X × X | 1 - h < q p.1 + q p.2 ∧ q p.1 + q p.2 ≤ 1}
    ENNReal.ofReal (1 - h) * ENNReal.ofReal h ≤ (ν.prod ν) S ∧
      ∀ B : Set X, MeasurableSet B →
        (ν.prod ν) (S ∩ Prod.fst ⁻¹' B) ≤ ν B * ENNReal.ofReal h := by
  intro S
  let D (t : ℝ) : Set X := {x | q x ≤ t}
  let F (a : ℝ) : Set X := {y | 1 - h - a < q y ∧ q y ≤ 1 - a}
  have hD (t : ℝ) : MeasurableSet (D t) := measurableSet_le hq measurable_const
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ν (D t) = ENNReal.ofReal t :=
    hdisc t ht
  have hinner (a : ℝ) (ha : a ∈ Icc (0 : ℝ) (1 - h)) :
      ν (F a) = ENNReal.ofReal h := by
    obtain ⟨ha₀, ha₁⟩ := ha
    have hl : 1 - h - a ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hu : 1 - a ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hsub : D (1 - h - a) ⊆ D (1 - a) := by
      intro y hy
      change q y ≤ 1 - h - a at hy
      change q y ≤ 1 - a
      linarith
    have he : F a = D (1 - a) \ D (1 - h - a) := by
      ext y
      change (1 - h - a < q y ∧ q y ≤ 1 - a) ↔
        (q y ≤ 1 - a ∧ ¬ q y ≤ 1 - h - a)
      rw [not_le, and_comm]
    have hn : ν (D (1 - h - a)) ≠ ⊤ := by rw [hd _ hl]; simp
    have hdiff : ν (D (1 - a) \ D (1 - h - a)) =
        ν (D (1 - a)) - ν (D (1 - h - a)) := by
      apply measure_sdiff <;> first
        | exact hsub
        | exact (hD _).nullMeasurableSet
        | exact hn
    rw [he, hdiff, hd _ hu, hd _ hl]
    conv_rhs => rw [show h = (1 - a) - (1 - h - a) by ring]
    rw [ENNReal.ofReal_sub _ hl.1]
  have hupper (a : ℝ) (ha : 0 ≤ a) : ν (F a) ≤ ENNReal.ofReal h := by
    by_cases H : a ≤ 1 - h
    · exact (hinner a ⟨ha, H⟩).le
    · have hsub : F a ⊆ D h := by
        intro y hy
        have hy' : q y ≤ 1 - a := hy.2
        change q y ≤ h
        linarith only [hy', lt_of_not_ge H]
      exact (measure_mono hsub).trans_eq (hd _ ⟨hh₀, hh₁⟩)
  have hQ : Measurable (fun p : X × X => q p.1 + q p.2) :=
    (hq.comp measurable_fst).add (hq.comp measurable_snd)
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const hQ).inter (measurableSet_le hQ measurable_const)
  have hfiber (x : X) : Prod.mk x ⁻¹' S = F (q x) := by
    ext y
    change (1 - h < q x + q y ∧ q x + q y ≤ 1) ↔
      (1 - h - q x < q y ∧ q y ≤ 1 - q x)
    constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith
  have hI (B : Set X) (hB : MeasurableSet B) :
      (∫⁻ x, B.indicator (fun _ => ENNReal.ofReal h) x ∂ν) =
        ν B * ENNReal.ofReal h := by
    rw [lintegral_indicator hB]
    simp [mul_comm]
  constructor
  · rw [Measure.prod_apply hS]
    calc
      _ = ∫⁻ x, (D (1 - h)).indicator (fun _ => ENNReal.ofReal h) x ∂ν := by
        rw [hI _ (hD _), hd _ ⟨by linarith, by linarith⟩]
      _ ≤ _ := by
        apply lintegral_mono
        intro x
        change (D (1 - h)).indicator (fun _ => ENNReal.ofReal h) x ≤ ν (Prod.mk x ⁻¹' S)
        rw [hfiber x]
        by_cases hx : x ∈ D (1 - h)
        · rw [indicator_of_mem hx, hinner _ ⟨hq₀ x, hx⟩]
        · simp [indicator_of_notMem hx]
  · intro B hB
    rw [Measure.prod_apply (hS.inter (measurable_fst hB)), ← hI B hB]
    apply lintegral_mono
    intro x
    change ν (Prod.mk x ⁻¹' (S ∩ Prod.fst ⁻¹' B)) ≤
      B.indicator (fun _ => ENNReal.ofReal h) x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      have hsub : Prod.mk x ⁻¹' (S ∩ Prod.fst ⁻¹' B) ⊆ Prod.mk x ⁻¹' S :=
        fun _ hy => hy.1
      calc
        _ ≤ ν (Prod.mk x ⁻¹' S) := measure_mono hsub
        _ ≤ _ := by rw [hfiber x]; exact hupper _ (hq₀ x)
    · have he : Prod.mk x ⁻¹' (S ∩ Prod.fst ⁻¹' B) = ∅ := by
        ext y
        change (((x, y) ∈ S) ∧ x ∈ B) ↔ False
        simp [hx]
      simp [he, indicator_of_notMem hx]

theorem annularProbe_ellipsoid_cover_price {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] (q : X → ℝ) (hq : Measurable q)
    (hq₀ : ∀ x, 0 ≤ q x)
    (hdisc : ∀ t ∈ Icc (0 : ℝ) 1, ν {x | q x ≤ t} = ENNReal.ofReal t)
    {K : Set Space} {m : ℕ} {c : Fin m → Cylinder} (hc : Covers K c)
    (f : X × X → Space) (hf : ∀ p, q p.1 + q p.2 ≤ 1 → f p ∈ K)
    (T : Fin m → X × X → X × X)
    (hT : ∀ i, MeasurePreserving (T i) (ν.prod ν) (ν.prod ν))
    (hQ : ∀ i p, q (T i p).1 + q (T i p).2 = q p.1 + q p.2)
    (B : Fin m → Set X) (hB : ∀ i, MeasurableSet (B i))
    (hit : ∀ i p, f p ∈ (c i).carrier → (T i p).1 ∈ B i)
    (scale : Fin m → ℝ) (hs : ∀ i, 0 < scale i)
    (hprice : ∀ i, ν (B i) ≤ ENNReal.ofReal (area (c i).base / scale i)) :
    1 ≤ ∑ i, area (c i).base / scale i := by
  classical
  let w (i : Fin m) := area (c i).base / scale i
  let W := ∑ i, w i
  have hw (i : Fin m) : 0 ≤ w i := div_nonneg ENNReal.toReal_nonneg (hs i).le
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
  change 1 ≤ W
  by_contra! hbad
  let h := (1 - W) / 2
  have hh : 0 < h := by dsimp [h]; linarith
  have hh' : h ≤ 1 := by dsimp [h]; linarith
  let S := {p : X × X | 1 - h < q p.1 + q p.2 ∧ q p.1 + q p.2 ≤ 1}
  let G (i : Fin m) := S ∩ Prod.fst ⁻¹' B i
  obtain ⟨hm, hp⟩ := annularProbe_mass ν q hq hq₀ hdisc hh.le hh'
  have hmQ : Measurable (fun p : X × X => q p.1 + q p.2) :=
    (hq.comp measurable_fst).add (hq.comp measurable_snd)
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const hmQ).inter (measurableSet_le hmQ measurable_const)
  have hsub : S ⊆ ⋃ i, T i ⁻¹' G i := by
    intro p hz
    obtain ⟨i, hi⟩ := hc (f p) (hf p hz.2)
    refine mem_iUnion.mpr ⟨i, ?_, hit i p hi⟩
    change 1 - h < q (T i p).1 + q (T i p).2 ∧ q (T i p).1 + q (T i p).2 ≤ 1
    rwa [hQ]
  have hcap (i : Fin m) :
      (ν.prod ν) (T i ⁻¹' G i) ≤ ENNReal.ofReal (w i) * ENNReal.ofReal h := calc
    _ = Measure.map (T i) (ν.prod ν) (G i) :=
      (Measure.map_apply (hT i).measurable (hS.inter (measurable_fst (hB i)))).symm
    _ = (ν.prod ν) (G i) := by rw [(hT i).map_eq]
    _ ≤ ν (B i) * ENNReal.ofReal h := hp _ (hB i)
    _ ≤ _ := by gcongr; exact hprice i
  have H : ENNReal.ofReal ((1 - h) * h) ≤ ENNReal.ofReal (W * h) := calc
    _ = ENNReal.ofReal (1 - h) * ENNReal.ofReal h :=
      ENNReal.ofReal_mul (sub_nonneg.mpr hh')
    _ ≤ (ν.prod ν) S := hm
    _ ≤ (ν.prod ν) (⋃ i, T i ⁻¹' G i) := measure_mono hsub
    _ ≤ ∑ i, (ν.prod ν) (T i ⁻¹' G i) := by
      simpa only [tsum_fintype] using
        (measure_iUnion_le (μ := ν.prod ν) (fun i => T i ⁻¹' G i))
    _ ≤ ∑ i, ENNReal.ofReal (w i) * ENNReal.ofReal h :=
      Finset.sum_le_sum fun i _ => hcap i
    _ = ENNReal.ofReal (W * h) := by
      rw [← Finset.sum_mul, ENNReal.ofReal_mul hW]
      congr 1
      exact (ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i)).symm
  have R := ENNReal.toReal_mono (by simp) H
  rw [ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hh') hh.le),
    ENNReal.toReal_ofReal (mul_nonneg hW hh.le)] at R
  have hgap : W < 1 - h := by dsimp [h]; linarith
  exact (not_lt_of_ge R) (mul_lt_mul_of_pos_right hgap hh)

theorem annularProbe_complex_disc (t : ℝ) (ht : 0 ≤ t) :
    volume {z : ℂ | Real.pi * ‖z‖ ^ 2 ≤ t} = ENNReal.ofReal t := by
  let R := Real.sqrt (t / Real.pi)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hsq : R ^ 2 = t / Real.pi := Real.sq_sqrt (div_nonneg ht Real.pi_pos.le)
  have he : {z : ℂ | Real.pi * ‖z‖ ^ 2 ≤ t} = Metric.closedBall 0 R := by
    ext z
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    rw [mul_comm Real.pi, ← le_div_iff₀ Real.pi_pos]
    constructor
    · intro hz
      simpa only [Real.sqrt_sq (norm_nonneg z)] using Real.sqrt_le_sqrt hz
    · intro hz
      exact (pow_le_pow_left₀ (norm_nonneg z) hz 2).trans_eq hsq
  have hprod : Real.pi * R ^ 2 = t := by
    rw [hsq]
    field_simp
  have hm : ENNReal.ofReal Real.pi * ENNReal.ofReal R ^ 2 = ENNReal.ofReal t := by
    rw [pow_two, ← ENNReal.ofReal_mul hR, ← pow_two, ← ENNReal.ofReal_mul Real.pi_pos.le, hprod]
  have hpi : (↑NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    first
    | simpa only [NNReal.coe_pi] using (ENNReal.ofReal_coe_nnreal NNReal.pi).symm
    | change (↑NNReal.pi : ℝ≥0∞) = ENNReal.ofReal (NNReal.pi : ℝ)
      simp
  rw [he, Complex.volume_closedBall]
  simpa [hpi, mul_comm] using hm

private theorem annularProbe_product_haar :
    (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
  change ((volume : Measure ℂ).prod (volume : Measure ℂ)).IsAddHaarMeasure
  first
  | infer_instance
  | constructor <;> infer_instance
  | letI : ((volume : Measure ℂ).prod (volume : Measure ℂ)).IsAddLeftInvariant := by
      first
      | infer_instance
      | constructor
        rintro ⟨a, b⟩
        have ha : MeasurePreserving (fun z : ℂ => a + z) volume volume := by
          first | exact measurePreserving_add_left _ _ | exact?
        have hb : MeasurePreserving (fun z : ℂ => b + z) volume volume := by
          first | exact measurePreserving_add_left _ _ | exact?
        first
        | exact (ha.prodMap hb).map_eq
        | exact (ha.prod hb).map_eq
    letI : IsFiniteMeasureOnCompacts ((volume : Measure ℂ).prod (volume : Measure ℂ)) := by
      first
      | infer_instance
      | constructor
        intro s hs
        have hin : s ⊆ (Prod.fst '' s) ×ˢ (Prod.snd '' s) :=
          fun p hp => ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
        apply (measure_mono hin).trans_lt
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top (hs.image continuous_fst).measure_lt_top
          (hs.image continuous_snd).measure_lt_top
    first
    | constructor <;> infer_instance
    | letI : ((volume : Measure ℂ).prod (volume : Measure ℂ)).IsOpenPosMeasure := by
        first
        | infer_instance
        | constructor
          intro s hs hn
          have ho : IsOpen s := by assumption
          obtain ⟨p, hp⟩ : s.Nonempty := by assumption
          obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho p hp
          have hin : Metric.ball p.1 r ×ˢ Metric.ball p.2 r ⊆ s := by
            intro x hx
            apply hball
            change max (dist x.1 p.1) (dist x.2 p.2) < r
            exact max_lt hx.1 hx.2
          have hb (a : ℂ) : 0 < (volume : Measure ℂ) (Metric.ball a r) := by
            first
            | exact Metric.isOpen_ball.measure_pos _ ⟨a, Metric.mem_ball_self hr⟩
            | exact Metric.isOpen_ball.measure_pos (μ := volume) ⟨a, Metric.mem_ball_self hr⟩
            | exact?
          have H : 0 < ((volume : Measure ℂ).prod (volume : Measure ℂ)) s := by
            apply lt_of_lt_of_le _ (measure_mono hin)
            rw [Measure.prod_prod]
            exact mul_pos (hb _) (hb _)
          first | exact H | exact H.ne'
      constructor <;> infer_instance

theorem annularProbe_linear_volume (T : (ℂ × ℂ) ≃ₗ[ℝ] (ℂ × ℂ))
    (hd : |LinearMap.det T.toLinearMap| = 1) :
    MeasurePreserving T volume volume := by
  letI := annularProbe_product_haar
  have hn : LinearMap.det T.toLinearMap ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hd
    norm_num at hd
  refine ⟨T.toContinuousLinearEquiv.continuous.measurable, ?_⟩
  change Measure.map T.toLinearMap volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar]
  all_goals simp_all [abs_inv]

theorem annularProbe_energy_volume (T : (ℂ × ℂ) ≃ₗ[ℝ] (ℂ × ℂ))
    (hQ : ∀ p, ‖(T p).1‖ ^ 2 + ‖(T p).2‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) :
    MeasurePreserving T volume volume := by
  letI := annularProbe_product_haar
  let D (t : ℝ) := {z : ℂ | Real.pi * ‖z‖ ^ 2 ≤ t}
  let U := {p : ℂ × ℂ | Real.pi * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ≤ 1}
  have hD (t : ℝ) (ht : 0 ≤ t) : volume (D t) = ENNReal.ofReal t :=
    annularProbe_complex_disc t ht
  have hUm : MeasurableSet U := by
    change MeasurableSet {p : ℂ × ℂ | Real.pi * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ≤ 1}
    exact measurableSet_le (by fun_prop) measurable_const
  have hsmall : D (1/2) ×ˢ D (1/2) ⊆ U := by
    intro p hp
    have h₁ : Real.pi * ‖p.1‖ ^ 2 ≤ 1/2 := hp.1
    have h₂ : Real.pi * ‖p.2‖ ^ 2 ≤ 1/2 := hp.2
    change Real.pi * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ≤ 1
    rw [mul_add]
    linarith
  have hbig : U ⊆ D 1 ×ˢ D 1 := by
    intro p hp
    change Real.pi * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ≤ 1 at hp
    rw [mul_add] at hp
    have h₁ : 0 ≤ Real.pi * ‖p.1‖ ^ 2 := by positivity
    have h₂ : 0 ≤ Real.pi * ‖p.2‖ ^ 2 := by positivity
    exact ⟨show Real.pi * ‖p.1‖ ^ 2 ≤ 1 by linarith,
      show Real.pi * ‖p.2‖ ^ 2 ≤ 1 by linarith⟩
  have hpos : 0 < volume U := by
    apply lt_of_lt_of_le _ (measure_mono hsmall)
    change 0 < ((volume : Measure ℂ).prod volume) (D (1/2) ×ˢ D (1/2))
    rw [Measure.prod_prod, hD _ (by norm_num)]
    positivity
  have hfin : volume U < ⊤ := by
    apply (measure_mono hbig).trans_lt
    change ((volume : Measure ℂ).prod volume) (D 1 ×ˢ D 1) < ⊤
    simp [Measure.prod_prod, hD 1 zero_le_one]
  have hn : LinearMap.det T.toLinearMap ≠ 0 := by
    first
    | exact T.det.ne_zero
    | exact T.isUnit_det.ne_zero
    | intro hz
      have hi : T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id := by
        apply LinearMap.ext
        intro p
        exact T.symm_apply_apply p
      have H := congrArg (fun L : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ) => LinearMap.det L) hi
      simpa [LinearMap.det_comp, hz] using H
  have hT : Measurable T := T.toContinuousLinearEquiv.continuous.measurable
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0∞,
      Measure.map T.toLinearMap volume = k • (volume : Measure (ℂ × ℂ)) := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar]
    all_goals first | exact ⟨_, rfl⟩ | exact hn
  have hinv : T ⁻¹' U = U := by
    ext p
    change (Real.pi * (‖(T p).1‖ ^ 2 + ‖(T p).2‖ ^ 2) ≤ 1) ↔
      Real.pi * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ≤ 1
    rw [hQ]
  have he : k * volume U = volume U := calc
    _ = (k • (volume : Measure (ℂ × ℂ))) U := by simp [Measure.smul_apply]
    _ = Measure.map T.toLinearMap volume U := by rw [hk]
    _ = volume (T ⁻¹' U) := Measure.map_apply hT hUm
    _ = volume U := by rw [hinv]
  have hi : volume U * (volume U)⁻¹ = 1 := ENNReal.mul_inv_cancel hpos.ne' hfin.ne
  have hk1 : k = 1 := calc
    _ = k * (volume U * (volume U)⁻¹) := by rw [hi, mul_one]
    _ = 1 := by rw [← mul_assoc, he, hi]
  refine ⟨hT, ?_⟩
  change Measure.map T.toLinearMap volume = volume
  simpa [hk1] using hk

theorem annularProbe_four_real_price
    {K : Set Space} {m : ℕ} {c : Fin m → Cylinder} (hc : Covers K c)
    (f : ℂ × ℂ → Space)
    (hf : ∀ p, Real.pi * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ≤ 1 → f p ∈ K)
    (T : Fin m → (ℂ × ℂ) ≃ₗ[ℝ] (ℂ × ℂ))
    (hQ : ∀ i p, ‖(T i p).1‖ ^ 2 + ‖(T i p).2‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)
    (B : Fin m → Set ℂ) (hB : ∀ i, MeasurableSet (B i))
    (hit : ∀ i p, f p ∈ (c i).carrier → (T i p).1 ∈ B i)
    (scale : Fin m → ℝ) (hs : ∀ i, 0 < scale i)
    (hprice : ∀ i, volume (B i) ≤ ENNReal.ofReal (area (c i).base / scale i)) :
    1 ≤ ∑ i, area (c i).base / scale i := by
  apply annularProbe_ellipsoid_cover_price (volume : Measure ℂ)
    (fun z : ℂ => Real.pi * ‖z‖ ^ 2) (by fun_prop) (fun z => by positivity)
    (fun t ht => annularProbe_complex_disc t ht.1) hc f _ (fun i => T i)
    (fun i => annularProbe_energy_volume _ (hQ i)) _ B hB hit scale hs hprice
  · intro p hp
    apply hf
    rwa [mul_add]
  · intro i p
    simpa only [mul_add] using congrArg (fun x : ℝ => Real.pi * x) (hQ i p)
```
