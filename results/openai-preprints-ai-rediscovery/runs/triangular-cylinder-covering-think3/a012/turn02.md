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
      change (_ < _ ∧ _ ≤ _) ↔ (_ ≤ _ ∧ ¬ _ ≤ _)
      simp only [not_le, and_comm]
    have hn : ν (D (1 - h - a)) ≠ ⊤ := by rw [hd _ hl]; simp
    have hdiff : ν (D (1 - a) \ D (1 - h - a)) =
        ν (D (1 - a)) - ν (D (1 - h - a)) := by
      apply measure_diff <;> first
        | exact hsub
        | exact hD _
        | exact (hD _).nullMeasurableSet
        | exact hn
    rw [he, hdiff, hd _ hu, hd _ hl]
    conv_rhs => rw [show h = (1 - a) - (1 - h - a) by ring]
    rw [ENNReal.ofReal_sub hl.1]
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
        rw [hfiber]
        by_cases hx : x ∈ D (1 - h)
        · rw [indicator_of_mem hx, hinner _ ⟨hq₀ x, hx⟩]
        · simp [indicator_of_notMem hx]
  · intro B hB
    rw [Measure.prod_apply (hS.inter (measurable_fst hB)), ← hI B hB]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      calc
        _ ≤ ν (Prod.mk x ⁻¹' S) := measure_mono (fun y hy => hy.1)
        _ ≤ _ := by rw [hfiber]; exact hupper _ (hq₀ x)
    · have he : Prod.mk x ⁻¹' (S ∩ Prod.fst ⁻¹' B) = ∅ := by
        ext y
        change ((_ ∈ S) ∧ x ∈ B) ↔ False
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
    _ ≤ _ := mul_le_mul_right' (hprice i) _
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
```
