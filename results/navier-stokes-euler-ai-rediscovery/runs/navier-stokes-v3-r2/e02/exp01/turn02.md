```lean
private theorem small_time_of_dissipation {y : ℝ → ℝ} {T D θ : ℝ}
    (hT : 0 < T) (hy₀ : ∀ x, 0 ≤ y x)
    (hy : IntervalIntegrable y volume 0 (2 * T))
    (hD : (∫ x in (0 : ℝ)..(2 * T), y x) ≤ D) (hsmall : D / T < θ / 2) :
    ∃ s ∈ Icc T (2 * T), y s < θ / 2 := by
  have h₂ : T ≤ 2 * T := by linarith
  have h₀₂ : 0 ≤ 2 * T := hT.le.trans h₂
  have hy' : IntervalIntegrable y volume T (2 * T) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h₂]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h₀₂).mp hy).mono_set
      (fun x hx => ⟨hT.le.trans_lt hx.1, hx.2⟩)
  by_contra hn
  have hlo (x : ℝ) (hx : x ∈ Icc T (2 * T)) : θ / 2 ≤ y x :=
    le_of_not_gt (fun h => hn ⟨x, hx, h⟩)
  have hc := intervalIntegral.integral_mono_on h₂
    (intervalIntegrable_const (c := θ / 2)) hy' hlo
  rw [intervalIntegral.integral_const, smul_eq_mul] at hc
  have hm := intervalIntegral.integral_mono_interval hT.le h₂ (le_refl (2 * T))
    (Filter.Eventually.of_forall hy₀) hy
  have hlt := (div_lt_iff₀ hT).mp hsmall
  nlinarith [hc.trans (hm.trans hD)]

private theorem barrier_of_integrated_bound {y : ℝ → ℝ} {s t θ B : ℝ}
    (hst : s ≤ t) (hθ : 0 < θ) (hs : y s < θ / 2) (hB : B < θ / 2)
    (hy : ContinuousOn y (Icc s t))
    (hinc : ∀ b ∈ Icc s t, (∀ a ∈ Ioo s b, y a < θ) → y b - y s ≤ B) :
    y t < θ := by
  by_contra! ht
  let A := Icc s t ∩ y ⁻¹' Ici θ
  have hclosed : IsClosed A := hy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hc : IsCompact A := isCompact_Icc.of_isClosed_subset hclosed (fun _ hx => hx.1)
  have hne : A.Nonempty := ⟨t, ⟨hst, le_rfl⟩, ht⟩
  obtain ⟨b, hb, hmin⟩ := hc.exists_isLeast hne
  have hb₁ : b ∈ Icc s t := hb.1
  have hb₂ : θ ≤ y b := hb.2
  have hlow (a : ℝ) (ha : a ∈ Ioo s b) : y a < θ := by
    by_contra! h
    have haA : a ∈ A := ⟨⟨ha.1.le, ha.2.le.trans hb₁.2⟩, h⟩
    exact ha.2.not_ge (hmin haA)
  linarith [hinc b hb₁ hlow]

#check intervalIntegral.integral_mono_ae
#check intervalIntegral.integral_mono_ae_restrict
#check ae_restrict_mem
#check Set.Ioo_ae_eq_Ioc
#check MeasureTheory.Ioo_ae_eq_Ioc
#check MeasureTheory.IntegrableOn.mono_set
#check MeasureTheory.integral_Ioi_sub_Ioi
#check MeasureTheory.tendsto_integral_indicator_of_monotone
```
