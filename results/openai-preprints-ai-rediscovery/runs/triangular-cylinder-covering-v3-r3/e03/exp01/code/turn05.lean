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

private lemma fan_weighted_square {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) (a b : ℝ) :
    (p*a + q*b)^2 ≤ p*a^2 + q*b^2 := by
  calc
    (p*a + q*b)^2 ≤ (p+q)*(p*a^2 + q*b^2) := by
      nlinarith only [mul_nonneg (mul_nonneg hp hq) (sq_nonneg (a-b))]
    _ ≤ 1*(p*a^2 + q*b^2) :=
      mul_le_mul_of_nonneg_right hpq
        (add_nonneg (mul_nonneg hp (sq_nonneg a)) (mul_nonneg hq (sq_nonneg b)))
    _ = _ := one_mul _

-- Wedge coordinates X = λ₃ + λ₂/s, Y = λ₃ + λ₁/t.
-- For the middle cell X ≥ a, Y ≥ b, use barycentric translation weights
-- (0, t*(b-d), s*(a-d), d), leaving a homothetic simplex of scale 1-c.
lemma fan_anchor_certificate {s t a b : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hcap : s*a + t*b ≤ 1) :
    ∃ d ∈ Icc (0 : ℝ) (min a b), ∃ c ∈ Icc (0 : ℝ) 1,
      c = s*(a-d) + t*(b-d) + d ∧
      c^2 ≤ s*a^2 + t*b^2 ∧
      1/2 ≤ s*a^2 + t*b^2 + (1-c)^2 := by
  suffices h : ∃ d ∈ Icc (0 : ℝ) (min a b),
      s*(a-d) + t*(b-d) + d ≤ 1 ∧
      (s*(a-d) + t*(b-d) + d)^2 ≤ s*a^2 + t*b^2 by
    obtain ⟨d, hd, hc, hsq⟩ := h
    let c := s*(a-d) + t*(b-d) + d
    have hc₀ : 0 ≤ c := add_nonneg
      (add_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr (hd.2.trans (min_le_left _ _))))
        (mul_nonneg ht.1 (sub_nonneg.mpr (hd.2.trans (min_le_right _ _))))) hd.1
    have hc₂ : c^2 ≤ s*a^2 + t*b^2 := hsq
    refine ⟨d, hd, c, ⟨hc₀, hc⟩, rfl, hc₂, ?_⟩
    nlinarith only [hc₂, sq_nonneg (c-1/2)]
  by_cases hst : s+t ≤ 1
  · refine ⟨0, ⟨le_rfl, le_min ha hb⟩, ?_, ?_⟩
    · simpa using hcap
    · simpa using fan_weighted_square hs.1 ht.1 hst a b
  · by_cases hab : a ≤ b
    · refine ⟨a, ⟨ha, le_min le_rfl hab⟩, ?_⟩
      rw [show s*(a-a) + t*(b-a) + a = (1-t)*a + t*b by ring]
      have hcoef : 0 ≤ s-(1-t) := by linarith
      have hj := fan_weighted_square (sub_nonneg.mpr ht.2) ht.1
        (show 1-t+t ≤ 1 by linarith) a b
      constructor
      · nlinarith only [hcap, mul_nonneg hcoef ha]
      · nlinarith only [hj, mul_nonneg hcoef (sq_nonneg a)]
    · refine ⟨b, ⟨hb, le_min (le_of_not_ge hab) le_rfl⟩, ?_⟩
      rw [show s*(a-b) + t*(b-b) + b = s*a + (1-s)*b by ring]
      have hcoef : 0 ≤ t-(1-s) := by linarith
      have hj := fan_weighted_square hs.1 (sub_nonneg.mpr hs.2)
        (show s+(1-s) ≤ 1 by linarith) a b
      constructor
      · nlinarith only [hcap, mul_nonneg hcoef hb]
      · nlinarith only [hj, mul_nonneg hcoef (sq_nonneg b)]



end Problem
