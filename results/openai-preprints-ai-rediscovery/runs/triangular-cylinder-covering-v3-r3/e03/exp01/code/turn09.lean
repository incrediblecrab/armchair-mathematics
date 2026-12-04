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

private def fanInTet (x y z : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z ≤ 1

-- The two outer scores are positive multiples of s*a-y-s*z and
-- t*b-x-t*z; the central score is zero. No condition on the ratio
-- of the two positive multipliers is needed.
lemma fan_outer_inscribed {s t a b x y z : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hfit : a+t*b ≤ 1)
    (hv : fanInTet x y z) :
    let X := t*b+a*x
    let Y := s*a*y
    let Z := a*z
    fanInTet X Y Z ∧ 0 ≤ s*a-Y-s*Z ∧ t*b-X-t*Z ≤ 0 := by
  obtain ⟨hx,hy,hz,hxyz⟩ := hv
  dsimp only
  have hscale : s*a*y ≤ a*y := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) (mul_nonneg ha hy)]
  constructor
  · refine ⟨add_nonneg (mul_nonneg ht hb) (mul_nonneg ha hx),
      mul_nonneg (mul_nonneg hs.1 ha) hy, mul_nonneg ha hz, ?_⟩
    nlinarith only [hfit, hscale, mul_nonneg ha (sub_nonneg.mpr hxyz)]
  · constructor
    · have h : 0 ≤ 1-y-z := by linarith only [hx,hxyz]
      nlinarith only [mul_nonneg (mul_nonneg hs.1 ha) h]
    · nlinarith only [mul_nonneg ha hx, mul_nonneg ht (mul_nonneg ha hz)]

lemma fan_central_inscribed {s t a b c d x y z : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : d ∈ Icc (0 : ℝ) (min a b))
    (hc : c ∈ Icc (0 : ℝ) 1) (he : c = s*(a-d)+t*(b-d)+d)
    (hv : fanInTet x y z) :
    let X := t*(b-d)+(1-c)*x
    let Y := s*(a-d)+(1-c)*y
    let Z := d+(1-c)*z
    fanInTet X Y Z ∧ s*a-Y-s*Z ≤ 0 ∧ t*b-X-t*Z ≤ 0 := by
  obtain ⟨hx,hy,hz,hxyz⟩ := hv
  have hq := sub_nonneg.mpr hc.2
  have had := sub_nonneg.mpr (hd.2.trans (min_le_left a b))
  have hbd := sub_nonneg.mpr (hd.2.trans (min_le_right a b))
  dsimp only
  constructor
  · refine ⟨add_nonneg (mul_nonneg ht hbd) (mul_nonneg hq hx),
      add_nonneg (mul_nonneg hs had) (mul_nonneg hq hy),
      add_nonneg hd.1 (mul_nonneg hq hz), ?_⟩
    nlinarith only [he, mul_nonneg hq (sub_nonneg.mpr hxyz)]
  · constructor
    · nlinarith only [mul_nonneg hq hy, mul_nonneg hs (mul_nonneg hq hz)]
    · nlinarith only [mul_nonneg hq hx, mul_nonneg ht (mul_nonneg hq hz)]

-- Directional brightness of diag(1,s,1) applied to the coordinate
-- tetrahedron, divided by the common constant in the brightness formula.
-- The conclusion is relative to the *same* direction on the full body,
-- so it survives an arbitrary nonsingular affine change of tetrahedron.
lemma fan_compressed_brightness {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (x y z : ℝ) :
    s*(abs (x+y+z) + abs x + abs y + abs z) ≤
      abs (s*x+y+s*z) + s*abs x + abs y + s*abs z := by
  have he : s*(x+y+z) = (s*x+y+s*z) - (1-s)*y := by ring
  have h := abs_sub (s*x+y+s*z) ((1-s)*y)
  rw [← he, abs_mul, abs_of_nonneg hs.1, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hs.2)] at h
  linarith only [h]



end Problem
