```lean
noncomputable def annParam (r : ℝ) : ℝ := Real.log r / Real.log 2

def annHat (j t : ℝ) : ℝ := max 0 (1 - |t - j|)

theorem annHat_lip (j s t : ℝ) :
    |annHat j s - annHat j t| ≤ |s - t| := by
  have h₁ := abs_add_le (s - t) (t - j)
  have h₂ := abs_add_le (t - s) (s - j)
  rw [show s - t + (t - j) = s - j by ring] at h₁
  rw [show t - s + (s - j) = t - j by ring, abs_sub_comm t s] at h₂
  unfold annHat
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg (s - t)]

theorem annParam_change {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    r * |annParam R - annParam r| ≤ 2 * (R - r) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hi := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at hi
  have hh : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith
  have hR := lt_of_lt_of_le hr hrR
  have hlog := Real.log_le_sub_one_of_pos (div_pos hR hr)
  rw [Real.log_div hR.ne' hr.ne'] at hlog
  have hm := div_le_div_of_nonneg_right (Real.log_le_log hr hrR) hl.le
  unfold annParam
  rw [abs_of_nonneg (sub_nonneg.mpr hm), ← sub_div, ← mul_div_assoc,
      div_le_iff₀ hl]
  calc
    r * (Real.log R - Real.log r) ≤ r * (R / r - 1) :=
      mul_le_mul_of_nonneg_left hlog hr.le
    _ = R - r := by field_simp
    _ ≤ 2 * (R - r) * Real.log 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hrR) (sub_nonneg.mpr hh)]

theorem annWeight_change {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (j : ℝ) :
    r * |annHat j (annParam R) - annHat j (annParam r)| ≤ 2 * (R - r) :=
  (mul_le_mul_of_nonneg_left (annHat_lip j _ _) hr.le).trans (annParam_change hr hrR)

theorem annNetLower {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (ε : ℝ) (x y p q : X)
    (hx : dist x p ≤ ε) (hy : dist y q ≤ ε)
    (hf : ∀ u v, dist (f u) (f v) ≤ dist u v)
    (hpq : dist p q / 2 ≤ dist (f p) (f q)) :
    dist x y / 2 - 3 * ε ≤ dist (f x) (f y) := by
  have h := dist_triangle x p y
  have h' := dist_triangle p q y
  have g := dist_triangle (f p) (f x) (f q)
  have g' := dist_triangle (f x) (f y) (f q)
  rw [dist_comm q y] at h'
  rw [dist_comm (f p) (f x)] at g
  linarith [hf x p, hf y q]

theorem annHat_switch {i j s t : ℝ} (hij : 2 ≤ |i-j|)
    (hs : 0 < annHat i s) (ht : 0 < annHat j t) :
    annHat i s + annHat j t ≤ |s-t| := by
  have a : 0 < 1 - |s-i| := (lt_max_iff.mp hs).resolve_left (lt_irrefl _)
  have b : 0 < 1 - |t-j| := (lt_max_iff.mp ht).resolve_left (lt_irrefl _)
  have h₁ := abs_add_le (i-s) (s-t)
  have h₂ := abs_add_le (i-t) (t-j)
  rw [show i-s+(s-t) = i-t by ring, abs_sub_comm i s] at h₁
  rw [show i-t+(t-j) = i-j by ring] at h₂
  simp only [annHat, max_eq_right a.le, max_eq_right b.le]
  linarith

theorem annWeighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (w z : ℝ) (hw : 0 ≤ w) :
    w * dist u v - |w-z| * ‖v‖ ≤ dist (w • u) (z • v) ∧
    dist (w • u) (z • v) ≤ w * dist u v + |w-z| * ‖v‖ := by
  have h₁ : dist (w • u) (w • v) = w * dist u v := by
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
  have h₂ : dist (w • v) (z • v) = |w-z| * ‖v‖ := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have lo := dist_triangle (w • u) (z • v) (w • v)
  have hi := dist_triangle (w • u) (w • v) (z • v)
  rw [dist_comm (z • v) (w • v), h₁, h₂] at lo
  rw [h₁, h₂] at hi
  exact ⟨by linarith, hi⟩

theorem annWeightedChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hv : ‖v‖ ≤ r) (j : ℝ) :
    annHat j (annParam R) * dist u v - 2*(R-r) ≤
      dist (annHat j (annParam R) • u) (annHat j (annParam r) • v) ∧
    dist (annHat j (annParam R) • u) (annHat j (annParam r) • v) ≤
      dist u v + 2*(R-r) := by
  have w₀ : 0 ≤ annHat j (annParam R) := le_max_left .. 
  have w₁ : annHat j (annParam R) ≤ 1 :=
    max_le (by norm_num) (by linarith [abs_nonneg (annParam R - j)])
  obtain ⟨h₁,h₂⟩ := annWeighted u v _ (annHat j (annParam r)) w₀
  have err := mul_le_mul_of_nonneg_left hv
    (abs_nonneg (annHat j (annParam R) - annHat j (annParam r)))
  rw [mul_comm _ r] at err
  have h := err.trans (annWeight_change hr hrR j)
  have h' := mul_le_mul_of_nonneg_right w₁ (dist_nonneg (x := u) (y := v))
  constructor <;> linarith

theorem annProtectedBlock {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) {r R d ε j : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hv : ‖v‖ ≤ r)
    (hδ : R-r ≤ d/100) (hε : ε ≤ d/128)
    (hn : d/2 - 3*ε ≤ dist u v) (hw : 1/2 ≤ annHat j (annParam R)) :
    d/100 ≤ dist (annHat j (annParam R) • u) (annHat j (annParam r) • v) := by
  have h := (annWeightedChart u v hr hrR hv j).1
  have h' := mul_le_mul_of_nonneg_right hw (dist_nonneg (x := u) (y := v))
  linarith
```
