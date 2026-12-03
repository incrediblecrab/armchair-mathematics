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


noncomputable def rectHalf (a b p q w : ℝ) : ℝ :=
  max 0 (min (min (1-2*w) a) ((1-2*w+a)/2-p*w) +
         min (min (1+2*w) b) ((1+2*w+b)/2-q*w) - (1+2*w))

noncomputable def rectCap (a b d w : ℝ) : ℝ :=
  max 0 (min (min a b) ((a+b)/2-d*w))

theorem rectHalf_le_cap (a b p q w : ℝ) (hw : 0 ≤ w) :
    rectHalf a b p q w ≤ rectCap a b (p+q+2) w := by
  unfold rectHalf rectCap
  apply max_le_max_left
  let r := min (min (1-2*w) a) ((1-2*w+a)/2-p*w)
  let s := min (min (1+2*w) b) ((1+2*w+b)/2-q*w)
  change r+s-(1+2*w) ≤ _
  have hr₁ : r ≤ 1-2*w := (min_le_left ..).trans (min_le_left ..)
  have hr₂ : r ≤ a := (min_le_left ..).trans (min_le_right ..)
  have hr₃ : r ≤ (1-2*w+a)/2-p*w := min_le_right ..
  have hs₁ : s ≤ 1+2*w := (min_le_left ..).trans (min_le_left ..)
  have hs₂ : s ≤ b := (min_le_left ..).trans (min_le_right ..)
  have hs₃ : s ≤ (1+2*w+b)/2-q*w := min_le_right ..
  exact le_min (le_min (by linarith) (by linarith)) (by linarith)

theorem rectCap_integral_bound (m c d L : ℝ) (hm : 0 ≤ m) (hmc : m ≤ c)
    (hd : 0 < d) (hL : 0 ≤ L) :
    (∫ x in (0 : ℝ)..L, max 0 (min m (c-d*x))) ≤ m*(2*c-m)/(2*d) := by
  let f : ℝ → ℝ := fun x => max 0 (min m (c-d*x))
  let A := (c-m)/d
  let B := c/d
  let T := max L B
  have ha : 0 ≤ A := div_nonneg (sub_nonneg.mpr hmc) hd.le
  have hab : A ≤ B := (div_le_div_iff_of_pos_right hd).2 (by linarith)
  have hbt : B ≤ T := le_max_right ..
  have hda : d*A = c-m := by dsimp [A]; field_simp [hd.ne'] <;> ring
  have hdb : d*B = c := by dsimp [B]; field_simp [hd.ne'] <;> ring
  have hf : Continuous f := by dsimp [f]; fun_prop
  have i₀ : (∫ x in (0 : ℝ)..A, f x) = A*m := by
    calc
      _ = ∫ _x in (0 : ℝ)..A, m := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le ha] at hx
        have := mul_le_mul_of_nonneg_left hx.2 hd.le
        change max 0 (min m (c-d*x)) = m
        rw [min_eq_left (by linarith : m ≤ c-d*x), max_eq_right hm]
      _ = _ := by simp [intervalIntegral.integral_const, smul_eq_mul]
  have i₁ : (∫ x in A..B, f x) = (B-A)*c - d*((B^2-A^2)/2) := by
    calc
      _ = ∫ x in A..B, c-d*x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hab] at hx
        have := mul_le_mul_of_nonneg_left hx.1 hd.le
        have := mul_le_mul_of_nonneg_left hx.2 hd.le
        change max 0 (min m (c-d*x)) = c-d*x
        rw [min_eq_right (by linarith : c-d*x ≤ m), max_eq_right (by linarith)]
      _ = _ := by
        have hc : IntervalIntegrable (fun _ : ℝ => c) volume A B :=
          continuous_const.intervalIntegrable _ _
        have hh : IntervalIntegrable (fun x : ℝ => d*x) volume A B :=
          (show Continuous (fun x : ℝ => d*x) by fun_prop).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hc hh, intervalIntegral.integral_const,
            intervalIntegral.integral_const_mul d (fun x : ℝ => x), integral_id]
        <;> rfl
  have i₂ : (∫ x in B..T, f x) = 0 := by
    calc
      _ = ∫ _x in B..T, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hbt] at hx
        have := mul_le_mul_of_nonneg_left hx.1 hd.le
        exact max_eq_left ((min_le_right m (c-d*x)).trans (by linarith))
      _ = _ := by simp
  calc
    (∫ x in (0 : ℝ)..L, f x) ≤ ∫ x in (0 : ℝ)..T, f x :=
      intervalIntegral.integral_mono_interval le_rfl hL (le_max_left ..)
        (Filter.Eventually.of_forall (fun x => le_max_left 0 (min m (c-d*x))))
        (hf.intervalIntegrable ..)
    _ = ((∫ x in (0 : ℝ)..A, f x) + ∫ x in A..B, f x) + ∫ x in B..T, f x := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 A)
            (hf.intervalIntegrable A B),
          intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 B)
            (hf.intervalIntegrable B T)]
    _ = _ := by
      rw [i₀, i₁, i₂]
      dsimp [A, B]
      field_simp [hd.ne'] <;> ring

theorem rectHalf_integral_le (a b p q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (∫ w in (0 : ℝ)..(1/2 : ℝ), rectHalf a b p q w) ≤ a*b/(2*(p+q+2)) := by
  have hf : Continuous (rectHalf a b p q) := by unfold rectHalf; fun_prop
  have hg : Continuous (rectCap a b (p+q+2)) := by unfold rectCap; fun_prop
  have hm : min a b ≤ (a+b)/2 := by linarith [min_le_left a b, min_le_right a b]
  calc
    _ ≤ ∫ w in (0 : ℝ)..(1/2 : ℝ), rectCap a b (p+q+2) w :=
      intervalIntegral.integral_mono_on (by norm_num) (hf.intervalIntegrable ..)
        (hg.intervalIntegrable ..) fun w hw => rectHalf_le_cap a b p q w hw.1
    _ ≤ min a b * (2*((a+b)/2)-min a b)/(2*(p+q+2)) :=
      rectCap_integral_bound (min a b) ((a+b)/2) (p+q+2) (1/2)
        (le_min ha hb) hm (by linarith) (by norm_num)
    _ = _ := by
      rcases le_total a b with h | h
      · rw [min_eq_left h]; ring
      · rw [min_eq_right h]; ring

theorem rect_no_surplus (a b p q : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p^2+q^2+2) *
      ((∫ w in (0 : ℝ)..(1/2 : ℝ), rectHalf a b p q w) +
       (∫ w in (0 : ℝ)..(1/2 : ℝ), rectHalf b a q p w))^2 < (a*b)^2 := by
  let I := (∫ w in (0 : ℝ)..(1/2 : ℝ), rectHalf a b p q w) +
           (∫ w in (0 : ℝ)..(1/2 : ℝ), rectHalf b a q p w)
  change (p^2+q^2+2)*I^2 < (a*b)^2
  have hd : 0 < p+q+2 := by linarith
  have hk : p^2+q^2+2 < (p+q+2)^2 := by nlinarith [mul_nonneg hp hq]
  have hI₀ : 0 ≤ I := by
    apply add_nonneg <;> apply intervalIntegral.integral_nonneg (by norm_num) <;>
      exact fun _ _ => le_max_left ..
  have hI : I ≤ a*b/(p+q+2) := by
    calc
      I ≤ a*b/(2*(p+q+2)) + b*a/(2*(q+p+2)) :=
        add_le_add (rectHalf_integral_le a b p q ha.le hb.le hp hq)
          (rectHalf_integral_le b a q p hb.le ha.le hq hp)
      _ = _ := by
        rw [show q+p+2 = p+q+2 by ring]
        field_simp [hd.ne'] <;> ring
  have hsq : I^2 ≤ (a*b/(p+q+2))^2 := by
    simp only [pow_two]
    exact mul_le_mul hI hI hI₀ (hI₀.trans hI)
  calc
    _ ≤ (p^2+q^2+2)*(a*b/(p+q+2))^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ < (p+q+2)^2*(a*b/(p+q+2))^2 := mul_lt_mul_of_pos_right hk (by positivity)
    _ = _ := by field_simp [hd.ne'] <;> ring



end Problem
