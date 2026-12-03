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


private theorem cap_angle_bound (x : ℝ) (hx0 : 0 ≤ x) (hxp : x ≤ Real.pi) :
    Real.pi / 4 - x + Real.sin x * Real.cos x - Real.cos x ^ 2 ≤ 0 := by
  let f : ℝ → ℝ := fun y => Real.pi / 4 - y + Real.sin y * Real.cos y - Real.cos y ^ 2
  have df (y : ℝ) : HasDerivAt f (2 * Real.sin y * (Real.cos y - Real.sin y)) y := by
    have dc := Real.hasDerivAt_cos y
    have ds := Real.hasDerivAt_sin y
    have d := ((((hasDerivAt_const y (Real.pi / 4)).sub (hasDerivAt_id y)).add
      (ds.mul dc)).sub (dc.mul dc))
    simp only [f, pow_two]
    convert d using 1 <;> first
      | rfl
      | (try norm_num [id, smul_eq_mul]) <;> nlinarith only [Real.sin_sq_add_cos_sq y]
  have cont : Continuous f := by dsimp [f]; fun_prop
  have hfac (y : ℝ) :
      Real.sin (Real.pi / 4 - y) = (Real.sqrt 2 / 2) * (Real.cos y - Real.sin y) := by
    rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
    ring
  have hp : 0 < Real.sqrt 2 / 2 := by positivity
  have p := Real.pi_pos
  have left : MonotoneOn f (Icc 0 (Real.pi / 4)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cont.continuousOn
      (fun y _ => (df y).differentiableAt.differentiableWithinAt)
    intro y hy
    have h : y ∈ Icc 0 (Real.pi / 4) := interior_subset hy
    rw [(df y).deriv]
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ Real.pi / 4 - y by linarith [h.2])
      (show Real.pi / 4 - y ≤ Real.pi by linarith [h.1])
    rw [hfac] at hs
    have hd : 0 ≤ Real.cos y - Real.sin y := by
      by_contra! hn
      exact (not_lt_of_ge hs) (mul_neg_of_pos_of_neg hp hn)
    exact mul_nonneg (mul_nonneg (by norm_num)
      (Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2]))) hd
  have right : AntitoneOn f (Icc (Real.pi / 4) Real.pi) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) cont.continuousOn
      (fun y _ => (df y).differentiableAt.differentiableWithinAt)
    intro y hy
    have h : y ∈ Icc (Real.pi / 4) Real.pi := interior_subset hy
    rw [(df y).deriv]
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ y - Real.pi / 4 by linarith [h.1])
      (show y - Real.pi / 4 ≤ Real.pi by linarith [h.2])
    have hn : Real.sin (Real.pi / 4 - y) ≤ 0 := by
      rw [show Real.pi / 4 - y = -(y - Real.pi / 4) by ring, Real.sin_neg]
      linarith
    rw [hfac] at hn
    have hd : Real.cos y - Real.sin y ≤ 0 := by
      by_contra! hpos
      exact (not_lt_of_ge hn) (mul_pos hp hpos)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [h.1]) h.2)) hd
  have peak : f (Real.pi / 4) = 0 := by
    simp [f, Real.sin_pi_div_four, Real.cos_pi_div_four, pow_two]
  change f x ≤ 0
  rw [← peak]
  by_cases h : x ≤ Real.pi / 4
  · exact left ⟨hx0, h⟩ ⟨by linarith, le_rfl⟩ h
  · exact right ⟨le_rfl, by linarith⟩ ⟨le_of_not_ge h, hxp⟩ (le_of_not_ge h)

theorem centered_cap_mass_le (r R : ℝ) (hr : 0 < r) (hR : r ≤ R) :
    Real.pi * R ^ 2 - 4 * (R ^ 2 * Real.arccos (r / R) -
      r * Real.sqrt (R ^ 2 - r ^ 2)) ≤ 4 * r ^ 2 := by
  let x := Real.arccos (r / R)
  have hp : 0 < R := lt_of_lt_of_le hr hR
  have hc : Real.cos x = r / R :=
    Real.cos_arccos (by linarith [div_pos hr hp]) ((div_le_one hp).mpr hR)
  have hcR : Real.cos x * R = r := (eq_div_iff hp.ne').mp hc
  have hx0 : 0 ≤ x := Real.arccos_nonneg _
  have hxp : x ≤ Real.pi := Real.arccos_le_pi _
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxp
  have hsq : (Real.sin x * R) ^ 2 = R ^ 2 - r ^ 2 := by
    rw [← hcR]
    linear_combination R ^ 2 * Real.sin_sq_add_cos_sq x
  have hsR : Real.sqrt (R ^ 2 - r ^ 2) = Real.sin x * R := by
    rw [← hsq, Real.sqrt_sq (mul_nonneg hs hp.le)]
  change Real.pi * R ^ 2 - 4 * (R ^ 2 * x - r * Real.sqrt (R ^ 2 - r ^ 2)) ≤ 4 * r ^ 2
  rw [hsR, ← hcR]
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg (cap_angle_bound x hx0 hxp) (sq_nonneg R)]

theorem centered_cap_mass_at_peak (r : ℝ) (hr : 0 < r) :
    let R := Real.sqrt 2 * r
    Real.pi * R ^ 2 - 4 * (R ^ 2 * Real.arccos (r / R) -
      r * Real.sqrt (R ^ 2 - r ^ 2)) = 4 * r ^ 2 := by
  dsimp only
  have ht := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp : 0 < Real.sqrt 2 * r := by positivity
  have hratio : r / (Real.sqrt 2 * r) = Real.sqrt 2 / 2 := by
    apply (div_eq_iff hp.ne').mpr
    linear_combination -r / 2 * ht
  have hangle : Real.arccos (Real.sqrt 2 / 2) = Real.pi / 4 := by
    rw [← Real.cos_pi_div_four]
    exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hrad : (Real.sqrt 2 * r) ^ 2 - r ^ 2 = r ^ 2 := by
    rw [mul_pow, ht]
    ring
  rw [hratio, hangle, hrad, Real.sqrt_sq hr.le]
  ring

theorem translated_cap_slice_lower (q r t : ℝ) :
    4 * max (q - r) 0 ≤ max (q - (1 + 3 * t) * r) 0 +
      3 * max (q - (1 - t) * r) 0 := by
  by_cases h : 0 ≤ q - r
  · rw [max_eq_left h]
    nlinarith only [le_max_left (q - (1 + 3 * t) * r) 0,
      le_max_left (q - (1 - t) * r) 0]
  · rw [max_eq_right (le_of_not_ge h)]
    linarith only [le_max_right (q - (1 + 3 * t) * r) 0,
      le_max_right (q - (1 - t) * r) 0]



end Problem
