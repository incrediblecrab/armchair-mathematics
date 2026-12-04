```lean
open scoped ENNReal

namespace BipyramidOverlap

theorem visible_edge_cover (p x : Fin 3 → ℝ) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : ∀ i, t*p i ≤ x i)
    (hout : ∃ i, x i < 0) :
    ∃ i, p i < 0 ∧ ∃ s ∈ Icc (0 : ℝ) 1,
      x i = s*p i ∧ ∀ j, s*p j ≤ x j := by
  classical
  let N := Finset.univ.filter (fun i => x i < 0)
  have memN (i : Fin 3) : i ∈ N ↔ x i < 0 := by simp [N]
  obtain ⟨i₀,hi₀⟩ := hout
  have hn : N.Nonempty := ⟨i₀, (memN _).mpr hi₀⟩
  have negP (i : Fin 3) (hi : i ∈ N) : p i < 0 := by
    by_contra! h
    exact (not_lt_of_ge ((mul_nonneg ht h).trans (hx i))) ((memN _).mp hi)
  let ratio := fun i : Fin 3 => (-x i)/(-p i)
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image N ratio hn
  have hp := negP i hi
  have hs : 0 ≤ ratio i := div_nonneg (by linarith [(memN _).mp hi]) (by linarith)
  have hst : ratio i ≤ t := (div_le_iff₀ (neg_pos.mpr hp)).mpr (by linarith [hx i])
  refine ⟨i, hp, ratio i, ⟨hs,hst.trans ht'⟩, ?_, ?_⟩
  · have H : ratio i * (-p i) = -x i := div_mul_cancel₀ _ (neg_ne_zero.mpr hp.ne)
    linarith only [H]
  · intro j
    by_cases hj : j ∈ N
    · have H := (div_le_iff₀ (neg_pos.mpr (negP j hj))).mp (hmax j hj)
      linarith only [H]
    · have hpos : 0 ≤ x j := le_of_not_gt (fun h => hj ((memN _).mpr h))
      rcases le_total (p j) 0 with h | h
      · exact (mul_nonpos_of_nonneg_of_nonpos hs h).trans hpos
      · exact (mul_le_mul_of_nonneg_right hst h).trans (hx j)

def edgeFan (a b : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc a 0 ∧ z.2 ∈ Icc ((z.1/a)*b) (1-z.1/a+(z.1/a)*b)}

theorem edgeFan_measurable (a b : ℝ) : MeasurableSet (edgeFan a b) := by
  change MeasurableSet ((Prod.fst ⁻¹' Icc a (0 : ℝ)) ∩
    ({z : ℝ × ℝ | (z.1/a)*b ≤ z.2} ∩ {z | z.2 ≤ 1-z.1/a+(z.1/a)*b}))
  exact (measurableSet_Icc.preimage measurable_fst).inter
    ((measurableSet_le (by fun_prop) measurable_snd).inter
      (measurableSet_le measurable_snd (by fun_prop)))

theorem edgeFan_area (a b : ℝ) (ha : a < 0) :
    volume (edgeFan a b) = ENNReal.ofReal ((-a)/2) := by
  have fiber (z : ℝ) : volume (Prod.mk z ⁻¹' edgeFan a b) =
      (Icc a 0).indicator (fun z => ENNReal.ofReal (1-z/a)) z := by
    by_cases hz : z ∈ Icc a 0
    · rw [indicator_of_mem hz]
      have he : Prod.mk z ⁻¹' edgeFan a b = Icc ((z/a)*b) (1-z/a+(z/a)*b) := by
        ext y
        exact and_iff_right hz
      rw [he, Real.volume_Icc]
      congr 1
      ring
    · have he : Prod.mk z ⁻¹' edgeFan a b = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun _ hy => hz hy.1)
      rw [he, measure_empty, indicator_of_notMem hz]
  have hi : IntegrableOn (fun z : ℝ => 1-z/a) (Icc a 0) volume :=
    (by fun_prop : Continuous (fun z : ℝ => 1-z/a)).continuousOn.integrableOn_compact isCompact_Icc
  have hn : ∀ᵐ z ∂volume.restrict (Icc a 0), 0 ≤ 1-z/a := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc a 0) measurableSet_Icc] with z hz
    have H : (-z)/(-a) ≤ 1 := (div_le_iff₀ (neg_pos.mpr ha)).mpr (by linarith [hz.1])
    simpa only [neg_div_neg_eq, sub_nonneg] using H
  have hv : (∫ z in Icc a 0, 1-z/a) = (-a)/2 := by
    have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a 0 := intervalIntegrable_const
    have hd : IntervalIntegrable (fun z : ℝ => z/a) volume a 0 :=
      (by fun_prop : Continuous (fun z : ℝ => z/a)).intervalIntegrable _ _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha.le,
      intervalIntegral.integral_sub hc hd, intervalIntegral.integral_const,
      intervalIntegral.integral_div, integral_id]
    simp only [smul_eq_mul]
    field_simp [ha.ne] <;> ring
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply (edgeFan_measurable a b)]
  simp_rw [fiber]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal hi hn, hv]

def fanChart (i : Fin 3) (z : ℝ × ℝ) : ℝ × ℝ :=
  ![z, z.swap, (1-z.1-z.2,z.1)] i

theorem fanChart_area (i : Fin 3) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    volume (fanChart i ⁻¹' S) = volume S := by
  have hsw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    first | exact Measure.measurePreserving_swap | exact Measure.measurePreserving_swap _ _ | exact?
  have flip (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
      volume ((fun z : ℝ × ℝ => (z.1,1-z.1-z.2)) ⁻¹' B) = volume B := by
    have hm : Measurable (fun z : ℝ × ℝ => (z.1,1-z.1-z.2)) := by fun_prop
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply (hB.preimage hm), Measure.prod_apply hB]
    apply lintegral_congr
    intro x
    have ref : MeasurePreserving (fun y : ℝ => (1-x)-y) volume volume := by
      first | exact measurePreserving_sub_left volume (1-x)
            | exact Measure.measurePreserving_sub_left volume (1-x) | exact?
    exact ref.measure_preimage (hB.preimage (by fun_prop : Measurable (Prod.mk x))).nullMeasurableSet
  fin_cases i
  · rfl
  · exact hsw.measure_preimage hS.nullMeasurableSet
  · change volume ((fun z : ℝ × ℝ => (z.1,1-z.1-z.2)) ⁻¹' (Prod.swap ⁻¹' S)) = volume S
    exact (flip _ (hS.preimage hsw.measurable)).trans (hsw.measure_preimage hS.nullMeasurableSet)

end BipyramidOverlap
```
