import Mathlib

open Set MeasureTheory

namespace Problem

abbrev Space := EuclideanSpace ℝ (Fin 3)

def IsConvexBody (K : Set Space) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

noncomputable def projection (u z : Space) : Space := z - (inner ℝ u z) • u

noncomputable def area (B : Set Space) : ℝ := (Measure.euclideanHausdorffMeasure 2 B).toReal

noncomputable def shadowArea (K : Set Space) (u : Space) : ℝ := area (projection u '' K)

noncomputable def minShadowArea (K : Set Space) : ℝ :=
  sInf {a : ℝ | ∃ u : Space, ‖u‖ = 1 ∧ a = shadowArea K u}

structure Cylinder where
  axis : Space
  base : Set Space
  unit_axis : ‖axis‖ = 1
  perpendicular : ∀ z ∈ base, inner ℝ axis z = 0
  measurable : MeasurableSet base
  finite_area : Measure.euclideanHausdorffMeasure 2 base ≠ ⊤

def Cylinder.carrier (c : Cylinder) : Set Space :=
  {z | ∃ b ∈ c.base, ∃ r : ℝ, z = b + r • c.axis}

def Covers (K : Set Space) {m : ℕ} (c : Fin m → Cylinder) : Prop :=
  ∀ z ∈ K, ∃ i : Fin m, z ∈ (c i).carrier

noncomputable def totalArea {m : ℕ} (c : Fin m → Cylinder) : ℝ :=
  ∑ i : Fin m, area (c i).base

def P : Prop :=
  ∀ K : Set Space, IsConvexBody K → ∀ (m : ℕ) (c : Fin m → Cylinder),
    Covers K c → minShadowArea K / 2 ≤ totalArea c


-- from e01/library/l00
open Set Filter MeasureTheory Real intervalIntegral in
lemma crossing_section_profile_integral (miss : ℝ → ENNReal)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1/2))
    (hprofile : ∀ s ∈ Icc (1/2-r) (1/2+r),
      ENNReal.ofReal (r^2 - (s-1/2)^2) ≤ miss s) :
    ENNReal.ofReal (4/3 * r^3) ≤ ∫⁻ s in Ioc (1/2-r) (1/2+r), miss s := by
  let a : ℝ := 1/2-r
  let b : ℝ := 1/2+r
  have hab : a ≤ b := by dsimp only [a,b]; linarith [hr.1]
  have hi : IntervalIntegrable (fun s : ℝ => r^2 - (s-1/2)^2) volume a b :=
    (show Continuous (fun s : ℝ => r^2 - (s-1/2)^2) by fun_prop).intervalIntegrable a b
  have hval : (∫ s in a..b, r^2 - (s-1/2)^2) = 4/3*r^3 := by
    have hi₀ : IntervalIntegrable (fun _ : ℝ => r^2-1/4) volume a b :=
      continuous_const.intervalIntegrable a b
    have hi₁ : IntervalIntegrable (fun s : ℝ => s) volume a b :=
      continuous_id.intervalIntegrable a b
    have hi₂ : IntervalIntegrable (fun s : ℝ => s^2) volume a b :=
      (show Continuous (fun s : ℝ => s^2) by fun_prop).intervalIntegrable a b
    have hi₃ : IntervalIntegrable (fun s : ℝ => s-s^2) volume a b := hi₁.sub hi₂
    calc
      _ = ∫ s in a..b, (r^2-1/4) + (s-s^2) := by
        apply intervalIntegral.integral_congr
        intro s _
        ring
      _ = 4/3*r^3 := by
        rw [intervalIntegral.integral_add hi₀ hi₃, intervalIntegral.integral_sub hi₁ hi₂,
          intervalIntegral.integral_const, integral_id, integral_pow]
        simp only [smul_eq_mul, a, b]
        ring
  have hmem : ∀ᵐ s ∂(volume.restrict (Ioc a b)), s ∈ Ioc a b :=
    ae_restrict_mem measurableSet_Ioc
  have hpos : ∀ᵐ s ∂(volume.restrict (Ioc a b)), 0 ≤ r^2 - (s-1/2)^2 := by
    filter_upwards [hmem] with s hs
    change 1/2-r < s ∧ s ≤ 1/2+r at hs
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.1.le) (sub_nonneg.mpr hs.2)]
  have hion : IntegrableOn (fun s : ℝ => r^2 - (s-1/2)^2) (Ioc a b) volume := by
    first | exact hi.1 | exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi
  change ENNReal.ofReal (4/3 * r^3) ≤ ∫⁻ s in Ioc a b, miss s
  rw [← hval, intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal hion hpos]
  apply lintegral_mono_ae
  filter_upwards [hmem] with s hs
  exact hprofile s ⟨hs.1.le, hs.2⟩

-- In a chart (height, test-axis coordinate, seam coordinate), E is
-- the medial cell shadow along the seam, and F is the full cell shadow
-- along the test axis. This step converts chord comparisons to areas.
lemma fan_length_from_chords {E F : Set ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hc : IsCompact E)
    (hw : ∀ a ∈ E, ∀ b ∈ E, a ≤ b →
      ∃ s t : ℝ, Icc s t ⊆ F ∧ k*(b-a) ≤ t-s) :
    ENNReal.ofReal k * volume E ≤ volume F := by
  rcases E.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨a,ha⟩ : ∃ a, IsLeast E a := by
    first | exact hc.exists_isLeast h | exact?
  obtain ⟨b,hb⟩ : ∃ b, IsGreatest E b := by
    first | exact hc.exists_isGreatest h | exact?
  have hab : a ≤ b := ha.2 hb.1
  obtain ⟨s,t,hF,hwidth⟩ := hw a ha.1 b hb.1 hab
  have hE : E ⊆ Icc a b := fun x hx => ⟨ha.2 hx,hb.2 hx⟩
  calc
    _ ≤ ENNReal.ofReal k * volume (Icc a b) := by
      exact mul_le_mul_left' (measure_mono hE) _
    _ = ENNReal.ofReal (k*(b-a)) := by
      rw [Real.volume_Icc, ENNReal.ofReal_mul hk]
    _ ≤ ENNReal.ofReal (t-s) := ENNReal.ofReal_le_ofReal hwidth
    _ = volume (Icc s t) := Real.volume_Icc.symm
    _ ≤ _ := measure_mono hF

lemma fan_area_from_chords {E F : Set (ℝ × ℝ)} {k : ℝ} (hk : 0 ≤ k)
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hc : ∀ h : ℝ, IsCompact (Prod.mk h ⁻¹' E))
    (hw : ∀ h a : ℝ, (h,a) ∈ E → ∀ b : ℝ, (h,b) ∈ E → a ≤ b →
      ∃ s t : ℝ, Icc s t ⊆ Prod.mk h ⁻¹' F ∧ k*(b-a) ≤ t-s) :
    ENNReal.ofReal k * (volume.prod volume) E ≤ (volume.prod volume) F := by
  rw [Measure.prod_apply hE, Measure.prod_apply hF]
  calc
    _ = ∫⁻ h : ℝ, ENNReal.ofReal k * volume (Prod.mk h ⁻¹' E) := by
      first
      | exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      | rw [lintegral_const_mul _ (measurable_measure_prodMk_left hE)]
    _ ≤ _ := lintegral_mono fun h =>
      fan_length_from_chords hk (hc h) (hw h)



end Problem
