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


noncomputable def capPrefix (t x : ℝ) : ℝ :=
  if x ≤ t then 3 * (1 - t) * x ^ 2 / (1 - t ^ 3)
  else (3 * x ^ 2 - 2 * x ^ 3 - t ^ 3) / (1 - t ^ 3)

noncomputable def capSurplus (t price : ℝ) : ℝ :=
  ((max t (1 - price * (1 - t ^ 3) / 3)) ^ 3 - t ^ 3) / (1 - t ^ 3)

theorem cap_denom_pos {t : ℝ} (ht : 0 ≤ t) (ht₁ : t < 1) : 0 < 1 - t ^ 3 := by
  have h : t ^ 3 < (1 : ℝ) ^ 3 := by gcongr
  linarith

theorem capPrefix_dual {t x : ℝ} (price : ℝ) (ht : 0 ≤ t) (ht₁ : t < 1)
    (hx : 0 ≤ x) :
    capPrefix t x ≤ price * x ^ 2 + capSurplus t price := by
  let d := 1 - t ^ 3
  let q := max t (1 - price * d / 3)
  have hd : 0 < d := cap_denom_pos ht ht₁
  have htq : t ≤ q := le_max_left _ _
  have hq := ht.trans htq
  have hl : 3 - 3 * q ≤ price * d := by
    linarith [show 1 - price * d / 3 ≤ q from le_max_right _ _]
  have htan : capPrefix t x ≤ ((3 - 3 * q) * x ^ 2 + q ^ 3 - t ^ 3) / d := by
    unfold capPrefix
    split_ifs with h
    · apply div_le_div_of_nonneg_right _ hd.le
      have ha := mul_nonneg (sq_nonneg (q - t)) (show 0 ≤ q + 2 * t by linarith)
      have hb := mul_nonneg (sub_nonneg.mpr htq)
        (mul_nonneg (sub_nonneg.mpr h) (add_nonneg ht hx))
      nlinarith only [ha, hb]
    · apply div_le_div_of_nonneg_right _ hd.le
      nlinarith only [mul_nonneg (sq_nonneg (x - q)) (show 0 ≤ 2 * x + q by linarith)]
  change capPrefix t x ≤ price * x ^ 2 + (q ^ 3 - t ^ 3) / d
  calc
    _ ≤ _ := htan
    _ ≤ (price * d * x ^ 2 + q ^ 3 - t ^ 3) / d := by
      apply div_le_div_of_nonneg_right _ hd.le
      linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg x)]
    _ = _ := by field_simp [hd.ne']; ring

/-- The intercept is attained, including the regime where taking no base is optimal. -/
theorem capSurplus_attained {t price : ℝ} (ht : 0 ≤ t) (ht₁ : t < 1) (hl : 0 ≤ price) :
    ∃ x ∈ Icc (0 : ℝ) 1, capPrefix t x = price * x ^ 2 + capSurplus t price := by
  let d := 1 - t ^ 3
  let q := 1 - price * d / 3
  have hd : 0 < d := cap_denom_pos ht ht₁
  rcases le_or_gt q t with h | h
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp [capPrefix, ht, capSurplus, max_eq_left (show 1 - price * (1 - t ^ 3) / 3 ≤ t from h)]
  · have hq₁ : q ≤ 1 := by
      dsimp only [q]
      linarith [mul_nonneg hl hd.le]
    refine ⟨q, ⟨ht.trans h.le, hq₁⟩, ?_⟩
    unfold capPrefix capSurplus
    rw [if_neg (not_le.mpr h),
      max_eq_right (show t ≤ 1 - price * (1 - t ^ 3) / 3 from h.le)]
    change (3 * q ^ 2 - 2 * q ^ 3 - t ^ 3) / d = price * q ^ 2 + (q ^ 3 - t ^ 3) / d
    apply (div_eq_iff hd.ne').2
    rw [add_mul, div_mul_cancel₀ _ hd.ne']
    have he : price * d = 3 - 3 * q := by dsimp only [q]; ring
    calc
      _ = (3 - 3 * q) * q ^ 2 + (q ^ 3 - t ^ 3) := by ring
      _ = _ := by rw [← he]; ring

/-- Here `a i` is the shadow area divided by the minimum shadow area, `x i` the
square root of the relative base fraction, and `v i` the captured volume fraction.
An overlap lower bound reduces the surplus needed to certify the half-price bound. -/
theorem capped_family_price {m : ℕ} (a t x v : Fin m → ℝ) {price overlap : ℝ}
    (hl : 0 < price) (ht : ∀ i, 0 ≤ t i) (ht₁ : ∀ i, t i < 1)
    (hx : ∀ i, 0 ≤ x i) (hv : ∀ i, v i ≤ capPrefix (t i) (x i))
    (hcover : 1 + overlap ≤ ∑ i, v i)
    (hcert : price / 2 + ∑ i, capSurplus (t i) (price * a i) ≤ 1 + overlap) :
    1 / 2 ≤ ∑ i, a i * (x i) ^ 2 := by
  have hmass : 1 + overlap ≤
      price * (∑ i, a i * (x i) ^ 2) + ∑ i, capSurplus (t i) (price * a i) := by
    calc
      _ ≤ ∑ i, v i := hcover
      _ ≤ ∑ i, (price * (a i * (x i) ^ 2) + capSurplus (t i) (price * a i)) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [mul_assoc] using
          (hv i).trans (capPrefix_dual (price * a i) (ht i) (ht₁ i) (hx i))
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  by_contra! hsmall
  linarith [mul_lt_mul_of_pos_left hsmall hl]



end Problem
