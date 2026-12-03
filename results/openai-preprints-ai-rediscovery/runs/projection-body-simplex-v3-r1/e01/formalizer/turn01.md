```lean
open scoped Pointwise Topology

theorem gamma_nonneg' {m : ℕ} (u : E m) : 0 ≤ gamma u :=
  (Finset.sum_nonneg fun i _ => le_max_right (u i) 0).trans (le_max_left _ _)

theorem gamma_smul' {m : ℕ} (u : E m) {t : ℝ} (ht : 0 ≤ t) :
    gamma (t • u) = t * gamma u := by
  have hm (a : ℝ) : max (t * a) 0 = t * max a 0 := by
    rcases le_total a 0 with h | h
    · simp [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht h)]
    · simp [max_eq_left h, max_eq_left (mul_nonneg ht h)]
  change max (∑ i, max (t * u i) 0) (∑ i, max (-(t * u i)) 0) = _
  simp only [← mul_neg, hm, ← Finset.mul_sum, gamma]
  rcases le_total (∑ i, max (u i) 0) (∑ i, max (-(u i)) 0) with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h ht)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h ht)]

theorem simplex_compact' (m : ℕ) : IsCompact (simplex m) := by
  unfold simplex
  have hf := (Set.finite_range (fun i : Fin m => EuclideanSpace.single i (1 : ℝ))).insert 0
  first | exact hf.isCompact_convexHull | exact? 

theorem simplex_convex' (m : ℕ) : Convex ℝ (simplex m) := convex_convexHull _ _

theorem simplex_sweep_sub' {m : ℕ} (u : E m) {t : ℝ} (ht : 0 ≤ t) :
    simplex m + ((fun s : ℝ => s • u) '' Icc 0 t) ⊆
      (fun y : E m => -(t • posPart (-u)) + y) '' coordSimplex m (1 + t * gamma u) := by
  rintro x ⟨z, hz, _, ⟨s, hs, rfl⟩, rfl⟩
  rw [simplex_eq_coordSimplex] at hz
  refine ⟨t • posPart (-u) + (z + s • u), ⟨?_, ?_⟩, by abel⟩
  · intro i
    change 0 ≤ t * max (-(u i)) 0 + (z i + s * u i)
    rcases le_total (u i) 0 with hi | hi
    · rw [max_eq_left (neg_nonneg.mpr hi)]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) hi, hz.1 i]
    · rw [max_eq_right (neg_nonpos.mpr hi)]
      linarith [mul_nonneg hs.1 hi, hz.1 i]
  · change ∑ i, (t * max (-(u i)) 0 + (z i + s * u i)) ≤ _
    have hid (a : ℝ) : a = max a 0 - max (-a) 0 := by
      rcases le_total a 0 with h | h
      · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    have hsum : ∑ i, u i = (∑ i, max (u i) 0) - ∑ i, max (-(u i)) 0 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hid _
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
    have ha : (∑ i, max (u i) 0) ≤ gamma u := le_max_left _ _
    have hb : (∑ i, max (-(u i)) 0) ≤ gamma u := le_max_right _ _
    nlinarith [hz.2, mul_le_mul_of_nonneg_left ha hs.1,
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hs.2)]

#check hasDerivAt_iff_tendsto_slope_zero
#check hasDerivAt_iff_tendsto_slope
#check HasDerivAt.tendsto_slope_zero_right
#check le_of_tendsto
#check le_of_tendsto_of_tendsto
#check PiLp.volume_preserving_ofLp
#check EuclideanSpace.volume_preserving_measurableEquiv
#check MeasurableEquiv.piFinSuccAbove
#check MeasurableEquiv.piFinAdd
#check Fin.appendEquiv
#check MeasureTheory.volume_stdSimplex
#check MeasureTheory.volume_convexHull
#check MeasureTheory.volume_convexHull_zero_basis
#check EuclideanSpace.volume_convexHull
#check MeasureTheory.volume_pi
#check MeasureTheory.Measure.addHaar_smul_of_nonneg
```
