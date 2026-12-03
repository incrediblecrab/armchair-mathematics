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


noncomputable def certificateDensity (q : ℝ) : ENNReal :=
  ENNReal.ofReal (1 / (Real.pi * Real.sqrt q))

theorem certificateDensity_of_nonpos {q : ℝ} (hq : q ≤ 0) :
    certificateDensity q = 0 := by
  simp [certificateDensity, Real.sqrt_eq_zero_of_nonpos hq]

theorem certificate_sine_jacobian {r s : ℝ} (hr : 0 < r)
    (hs : s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    |r * Real.cos s| * (1 / (Real.pi * Real.sqrt (r ^ 2 - (r * Real.sin s) ^ 2))) =
      1 / Real.pi := by
  have hc : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩
  have he : r ^ 2 - (r * Real.sin s) ^ 2 = (r * Real.cos s) ^ 2 := by
    linear_combination -(r ^ 2) * Real.sin_sq_add_cos_sq s
  rw [he, Real.sqrt_sq_eq_abs, abs_of_pos (mul_pos hr hc)]
  field_simp [Real.pi_ne_zero, hr.ne', hc.ne']

theorem certificate_sine_image {r : ℝ} (hr : 0 < r) :
    (fun s : ℝ => r * Real.sin s) '' Ioo (-(Real.pi / 2)) (Real.pi / 2) =
      Ioo (-r) r := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hc : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩
    have hl : -1 < Real.sin s := lt_of_le_of_ne (Real.neg_one_le_sin s) (by
      intro h
      have he := Real.sin_sq_add_cos_sq s
      rw [← h] at he
      nlinarith [sq_pos_of_pos hc])
    have hu : Real.sin s < 1 := lt_of_le_of_ne (Real.sin_le_one s) (by
      intro h
      have he := Real.sin_sq_add_cos_sq s
      rw [h] at he
      nlinarith [sq_pos_of_pos hc])
    exact ⟨by linarith [mul_lt_mul_of_pos_left hl hr],
      by linarith [mul_lt_mul_of_pos_left hu hr]⟩
  · intro hx
    have hl : -1 < x / r := (lt_div_iff₀ hr).2 (by linarith [hx.1])
    have hu : x / r < 1 := (div_lt_iff₀ hr).2 (by linarith [hx.2])
    have hsin := Real.sin_arcsin hl.le hu.le
    refine ⟨Real.arcsin (x / r), ⟨?_, ?_⟩, ?_⟩
    · apply lt_of_le_of_ne
      · linarith [Real.neg_pi_div_two_le_arcsin (x / r)]
      · intro h
        rw [← h, Real.sin_neg, Real.sin_pi_div_two] at hsin
        linarith
    · apply lt_of_le_of_ne (Real.arcsin_le_pi_div_two _)
      intro h
      rw [h, Real.sin_pi_div_two] at hsin
      linarith
    · change r * Real.sin (Real.arcsin (x / r)) = x
      rw [hsin]
      field_simp

theorem certificate_open_chord_mass {r : ℝ} (hr : 0 < r) :
    (∫⁻ x in Ioo (-r) r, certificateDensity (r ^ 2 - x ^ 2)) = 1 := by
  let I : Set ℝ := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have hI : MeasurableSet I := measurableSet_Ioo
  let f : ℝ → ℝ := fun s => r * Real.sin s
  have hd : ∀ s ∈ I, HasDerivWithinAt f (r * Real.cos s) I s :=
    fun s _ => ((Real.hasDerivAt_sin s).const_mul r).hasDerivWithinAt
  have hi : InjOn f I := by
    intro a ha b hb hab
    apply Real.strictMonoOn_sin.injOn ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩
    exact mul_left_cancel₀ hr.ne' hab
  calc
    _ = ∫⁻ s in I, ENNReal.ofReal |r * Real.cos s| *
        certificateDensity (r ^ 2 - (r * Real.sin s) ^ 2) := by
      rw [← certificate_sine_image hr]
      exact lintegral_image_eq_lintegral_abs_deriv_mul hI hd hi
        (fun x => certificateDensity (r ^ 2 - x ^ 2))
    _ = ∫⁻ _s : ℝ in I, ENNReal.ofReal (1 / Real.pi) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) hI] with s hs
      unfold certificateDensity
      rw [← ENNReal.ofReal_mul (abs_nonneg _), certificate_sine_jacobian hr hs]
    _ = 1 := by
      simp only [lintegral_const, Measure.restrict_apply_univ, I, Real.volume_Ioo]
      rw [show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring,
        ← ENNReal.ofReal_mul (by positivity)]
      simp [Real.pi_ne_zero]

theorem certificate_line_mass (q : ℝ) :
    (∫⁻ x : ℝ, certificateDensity (q - x ^ 2)) = if 0 < q then 1 else 0 := by
  by_cases hq : 0 < q
  · rw [if_pos hq]
    let r := Real.sqrt q
    have hr : 0 < r := Real.sqrt_pos.2 hq
    have hr2 : r ^ 2 = q := Real.sq_sqrt hq.le
    let J : Set ℝ := Ioo (-r) r
    have hi : (fun x : ℝ => certificateDensity (q - x ^ 2)) =
        J.indicator (fun x : ℝ => certificateDensity (q - x ^ 2)) := by
      funext x
      by_cases hx : x ∈ J
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        apply certificateDensity_of_nonpos
        change ¬ (-r < x ∧ x < r) at hx
        by_cases hl : -r < x
        · have hu : r ≤ x := le_of_not_gt (fun h => hx ⟨hl, h⟩)
          nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ x + r)]
        · have hu : x ≤ -r := le_of_not_gt hl
          nlinarith [mul_nonneg (by linarith : 0 ≤ -x - r) (by linarith : 0 ≤ r - x)]
    calc
      _ = ∫⁻ x : ℝ, J.indicator (fun y : ℝ => certificateDensity (q - y ^ 2)) x :=
        congrArg (fun g : ℝ → ENNReal => ∫⁻ x, g x) hi
      _ = 1 := by
        rw [lintegral_indicator (show MeasurableSet J from measurableSet_Ioo)]
        simpa only [J, hr2] using certificate_open_chord_mass hr
  · rw [if_neg hq]
    calc
      _ = ∫⁻ _x : ℝ, (0 : ENNReal) := by
        apply lintegral_congr
        intro x
        apply certificateDensity_of_nonpos
        nlinarith [sq_nonneg x]
      _ = 0 := by simp



end Problem
