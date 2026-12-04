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

-- A seam whose barycentric velocity has two positive and two negative
-- components transports mass between two pairs. At the half-mass slice
-- the two within-pair coordinates vary independently in [0,1/2].
private lemma fan_pair_fit {h p x₀ x₁ : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (h₀ : x₀ ∈ Icc (0 : ℝ) h) (h₁ : x₁ ∈ Icc (0 : ℝ) h) :
    p * max (x₁-x₀) 0 ≤ x₀+p*(x₁-x₀) ∧
    (1-p) * max (x₁-x₀) 0 ≤ h-(x₀+p*(x₁-x₀)) := by
  rcases le_total x₀ x₁ with ha | ha
  · rw [max_eq_left (sub_nonneg.mpr ha)]
    constructor <;> linarith only [h₀.1, h₁.2]
  · rw [max_eq_right (sub_nonpos.mpr ha)]
    simp only [mul_zero]
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hp.2) h₀.1, mul_nonneg hp.1 h₁.1]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr h₀.2),
        mul_nonneg hp.1 (sub_nonneg.mpr h₁.2)]

private lemma fan_pair_witness {h p x₀ x₁ : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (h₀ : x₀ ∈ Icc (0 : ℝ) h) (h₁ : x₁ ∈ Icc (0 : ℝ) h) (c : ℝ) :
    ∃ r ∈ Icc (0 : ℝ) 1, ∃ e ≥ 0,
      p*e ≤ x₀+r*(x₁-x₀) ∧ (1-p)*e ≤ h-(x₀+r*(x₁-x₀)) ∧
      max (x₁-x₀+p*c) 0 + max (x₀-x₁+(1-p)*c) 0 ≤ e+r*c := by
  rcases le_total 0 (x₁-x₀+p*c) with hA | hA <;>
    rcases le_total 0 (x₀-x₁+(1-p)*c) with hB | hB
  · rw [max_eq_left hA, max_eq_left hB]
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, 0, le_rfl, ?_, ?_, ?_⟩ <;>
      linarith only [h₁.1,h₁.2]
  · rw [max_eq_left hA, max_eq_right hB]
    obtain ⟨hl,hr⟩ := fan_pair_fit hp h₀ h₁
    exact ⟨p,hp,max (x₁-x₀) 0,le_max_right _ _,hl,hr,by linarith only [le_max_left (x₁-x₀) 0]⟩
  · rw [max_eq_right hA, max_eq_left hB]
    obtain ⟨hl,hr⟩ := fan_pair_fit hp h₁ h₀
    have he : x₀+(1-p)*(x₁-x₀) = x₁+p*(x₀-x₁) := by ring
    refine ⟨1-p,⟨sub_nonneg.mpr hp.2,by linarith only [hp.1]⟩,
      max (x₀-x₁) 0,le_max_right _ _,?_,?_,?_⟩
    · rwa [he]
    · rwa [he]
    · linarith only [le_max_left (x₀-x₁) 0]
  · rw [max_eq_right hA, max_eq_right hB]
    refine ⟨0,⟨le_rfl,zero_le_one⟩,0,le_rfl,?_,?_,?_⟩ <;>
      linarith only [h₀.1,h₀.2]

-- Take any segment in the middle rectangle of the quotient by the seam.
-- In its lifted trapezoidal fibers the extrema of transverse shadow height
-- are separated by at least the sum of the positive barycentric velocities
-- of the projection direction. That sum is half its barycentric l1 norm.
lemma fan_balanced_fiber_width {p q x₀ x₁ y₀ y₁ : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) (1/2)) (hx₁ : x₁ ∈ Icc (0 : ℝ) (1/2))
    (hy₀ : y₀ ∈ Icc (0 : ℝ) (1/2)) (hy₁ : y₁ ∈ Icc (0 : ℝ) (1/2)) (c : ℝ) :
    let feasible := fun (r d : ℝ) =>
      0 ≤ x₀+r*(x₁-x₀)+p*d ∧ 0 ≤ 1/2-(x₀+r*(x₁-x₀))+(1-p)*d ∧
      0 ≤ y₀+r*(y₁-y₀)-q*d ∧ 0 ≤ 1/2-(y₀+r*(y₁-y₀))-(1-q)*d
    ∃ r ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, ∃ d f : ℝ,
      feasible r d ∧ feasible s f ∧
      max (x₁-x₀+p*c) 0 + max (x₀-x₁+(1-p)*c) 0 +
        max (y₁-y₀-q*c) 0 + max (y₀-y₁-(1-q)*c) 0 ≤ (f-s*c)-(d-r*c) := by
  dsimp only
  obtain ⟨r,hr,e,he,hx,hx',hw⟩ := fan_pair_witness hp hx₀ hx₁ c
  obtain ⟨s,hs,f,hf,hy,hy',hv⟩ := fan_pair_witness hq hy₀ hy₁ (-c)
  have interp {a b k : ℝ} (ha : a ∈ Icc (0 : ℝ) (1/2))
      (hb : b ∈ Icc (0 : ℝ) (1/2)) (hk : k ∈ Icc (0 : ℝ) 1) :
      a+k*(b-a) ∈ Icc (0 : ℝ) (1/2) := by
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hk.2) ha.1, mul_nonneg hk.1 hb.1]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hk.2) (sub_nonneg.mpr ha.2),
        mul_nonneg hk.1 (sub_nonneg.mpr hb.2)]
  have hyr := interp hy₀ hy₁ hr
  have hxs := interp hx₀ hx₁ hs
  refine ⟨r,hr,s,hs,-e,f,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_⟩
  · linarith only [hx]
  · linarith only [hx']
  · nlinarith only [hyr.1,mul_nonneg hq.1 he]
  · nlinarith only [hyr.2,mul_nonneg (sub_nonneg.mpr hq.2) he]
  · nlinarith only [hxs.1,mul_nonneg hp.1 hf]
  · nlinarith only [hxs.2,mul_nonneg (sub_nonneg.mpr hp.2) hf]
  · linarith only [hy]
  · linarith only [hy']
  · simp only [mul_neg, ← sub_eq_add_neg] at hv
    linarith only [hw,hv]



end Problem
