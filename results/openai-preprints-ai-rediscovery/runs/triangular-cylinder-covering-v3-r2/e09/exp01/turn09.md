```lean
open scoped ENNReal

namespace BipyramidOverlap

def triangle (d : Fin 3 → ℝ) : Set (ℝ × ℝ) :=
  {p | d 0 ≤ p.1 ∧ d 1 ≤ p.2 ∧ d 2 ≤ 1 - p.1 - p.2}

theorem measurable_triangle (d : Fin 3 → ℝ) : MeasurableSet (triangle d) :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_const ((measurable_const.sub measurable_fst).sub measurable_snd)))

theorem triangle_area (d : Fin 3 → ℝ) :
    volume (triangle d) = ENNReal.ofReal ((max (1 - ∑ i, d i) 0)^2 / 2) := by
  classical
  let B := 1 - d 2 - d 1
  have hscale : B - d 0 = 1 - ∑ i, d i := by
    simp only [B, Fin.sum_univ_three]
    ring
  rw [← hscale]
  by_cases hab : d 0 ≤ B
  · rw [max_eq_left (sub_nonneg.mpr hab)]
    have fiber (x : ℝ) : volume (Prod.mk x ⁻¹' triangle d) =
        (Icc (d 0) B).indicator (fun z => ENNReal.ofReal (B-z)) x := by
      by_cases hx : d 0 ≤ x
      · have he : Prod.mk x ⁻¹' triangle d = Icc (d 1) (1-x-d 2) := by
          ext y
          change (d 0 ≤ x ∧ d 1 ≤ y ∧ d 2 ≤ 1-x-y) ↔ d 1 ≤ y ∧ y ≤ 1-x-d 2
          constructor
          · rintro ⟨_, hy, hz⟩
            exact ⟨hy, by linarith⟩
          · rintro ⟨hy, hz⟩
            exact ⟨hx, hy, by linarith⟩
        rw [he, Real.volume_Icc, show 1-x-d 2-d 1 = B-x by dsimp [B]; ring]
        by_cases hu : x ≤ B
        · rw [indicator_of_mem (show x ∈ Icc (d 0) B from ⟨hx, hu⟩)]
        · rw [indicator_of_notMem (fun h : x ∈ Icc (d 0) B => hu h.2),
            ENNReal.ofReal_eq_zero.mpr (by linarith : B-x ≤ 0)]
      · have he : Prod.mk x ⁻¹' triangle d = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr (fun _ hy => hx hy.1)
        rw [he, measure_empty, indicator_of_notMem (fun h : x ∈ Icc (d 0) B => hx h.1)]
    have hi : IntegrableOn (fun x : ℝ => B-x) (Icc (d 0) B) volume :=
      (by fun_prop : Continuous (fun x : ℝ => B-x)).continuousOn.integrableOn_compact isCompact_Icc
    have hn : ∀ᵐ x ∂volume.restrict (Icc (d 0) B), 0 ≤ B-x := by
      filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (d 0) B) measurableSet_Icc] with x hx
      exact sub_nonneg.mpr hx.2
    have hv : (∫ x in Icc (d 0) B, B-x) = (B-d 0)^2/2 := by
      have hc : IntervalIntegrable (fun _ : ℝ => B) volume (d 0) B := intervalIntegrable_const
      have hx : IntervalIntegrable (fun x : ℝ => x) volume (d 0) B :=
        continuous_id.intervalIntegrable _ _
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_sub hc hx, intervalIntegral.integral_const, integral_id]
      simp only [smul_eq_mul]
      ring
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply (measurable_triangle d)]
    simp_rw [fiber]
    rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal hi hn, hv]
  · have he : triangle d = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨h₀,h₁,h₂⟩ := hp
      dsimp only [B] at hab
      linarith
    rw [he, measure_empty, max_eq_right (by linarith : B-d 0 ≤ 0)]
    norm_num

def chartBody (a b : Fin 3 → ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {z | z.1 ∈ triangle (fun i => max (z.2*a i) (z.2*b i))}

theorem overlap_section_area (a b : Fin 3 → ℝ) (t s : ℝ) :
    volume ((fun p : ℝ × ℝ => (p,t)) ⁻¹'
      (chartBody a b ∩ (fun z : (ℝ × ℝ) × ℝ => (z.1,z.2+s)) ⁻¹' chartBody a b)) =
    ENNReal.ofReal ((max (1 - ∑ i, max (max (t*a i) (t*b i))
      (max ((t+s)*a i) ((t+s)*b i))) 0)^2 / 2) := by
  rw [← triangle_area]
  congr 1
  ext p
  simp only [mem_preimage, mem_inter_iff, chartBody, triangle, mem_setOf_eq, max_le_iff]
  tauto

end BipyramidOverlap
```
