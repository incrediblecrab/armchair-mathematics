```lean
namespace VortexTube.Shear

noncomputable def speedProfile (f df : ℝ → ℝ) (y : ℝ) : ℝ :=
  y * df y - f y / 2

theorem height_time {ε f df : ℝ → ℝ} {q t : ℝ} (he : 0 < ε t)
    (ht : HasDerivAt ε (-1) t)
    (hf : HasDerivAt f (df (q / ε t)) (q / ε t)) :
    HasDerivAt (fun s => Real.sqrt (ε s) * f (q / ε s))
      (speedProfile f df (q / ε t) / Real.sqrt (ε t)) t := by
  have ha : HasDerivAt (fun s => q / ε s) ((q / ε t) / ε t) t := by
    convert (hasDerivAt_const t q).div ht he.ne' using 1 <;> first | rfl | (field_simp; ring)
  have hc : HasDerivAt (fun s => f (q / ε s))
      (df (q / ε t) * ((q / ε t) / ε t)) t := hf.comp t ha
  have alg (r y a b : ℝ) (hr : r ≠ 0) :
      (y * b - a / 2) / r = -1 / (2 * r) * a + r * (b * (y / r ^ 2)) := by
    field_simp [hr] <;> ring
  have h := alg (Real.sqrt (ε t)) (q / ε t) (f (q / ε t)) (df (q / ε t))
    (Real.sqrt_pos.mpr he).ne'
  rw [Real.sq_sqrt he.le] at h
  convert (ht.sqrt he.ne').mul hc using 1 <;> first | rfl |
    (unfold speedProfile; linear_combination h)

theorem height_label {e q : ℝ} {f df : ℝ → ℝ} (he : 0 < e)
    (hf : HasDerivAt f (df (q / e)) (q / e)) :
    HasDerivAt (fun p => Real.sqrt e * f (p / e)) (df (q / e) / Real.sqrt e) q := by
  have ha : HasDerivAt (fun p : ℝ => p / e) (1 / e) q := (hasDerivAt_id q).div_const e
  have hc : HasDerivAt (fun p => f (p / e)) (df (q / e) * (1 / e)) q := hf.comp q ha
  have alg (r b : ℝ) (hr : r ≠ 0) : b / r = r * (b * (1 / r ^ 2)) := by
    field_simp [hr] <;> ring
  have h := alg (Real.sqrt e) (df (q / e)) (Real.sqrt_pos.mpr he).ne'
  rw [Real.sq_sqrt he.le] at h
  rw [h]
  exact hc.const_mul (Real.sqrt e)

theorem peak_sq (e b : ℝ) (he : 0 < e) (hb : |b| ≤ 1) :
    1 + (b / Real.sqrt e) ^ 2 ≤ 1 + 1 / e := by
  rw [div_pow, Real.sq_sqrt he.le]
  have hb' : b ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg b) hb 2
  linarith only [div_le_div_of_nonneg_right hb' he.le]

noncomputable def remaining (M : ℝ) : ℝ := 1 / (M ^ 2 - 1)

theorem first_level {M e : ℝ} (hM : 1 < M) (he : 0 < e) :
    1 + 1 / e < M ^ 2 ↔ remaining M < e := by
  have hp : 0 < M ^ 2 - 1 := by nlinarith
  unfold remaining
  rw [div_lt_iff₀ hp, ← lt_sub_iff_add_lt', div_lt_iff₀ he]
  constructor <;> intro h <;> linarith only [h, mul_comm (M ^ 2 - 1) e]

theorem exact_doubling_gap {M : ℝ} (hM : 1 < M) :
    remaining M - remaining (2 * M) =
      3 * M ^ 2 / ((M ^ 2 - 1) * (4 * M ^ 2 - 1)) := by
  have h₀ : 0 < M ^ 2 - 1 := by nlinarith
  have h₁ : 0 < 4 * M ^ 2 - 1 := by nlinarith
  have diff (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
      1 / a - 1 / b = (b - a) / (a * b) := by field_simp [ha, hb]
  unfold remaining
  rw [show (2 * M) ^ 2 = 4 * M ^ 2 by ring, diff _ _ h₀.ne' h₁.ne']
  congr 1 <;> ring

-- The interval in the conserved line label is chosen at the final level.
-- On its straight core the length gain is exactly two, at every transverse label.
theorem straight_core_doubling {M : ℝ} (hM : 1 < M) :
    let S := remaining (2 * M)
    0 < S ∧ S * Real.sqrt (1 + 1 / remaining (2 * M)) =
      2 * (S * Real.sqrt (1 + 1 / remaining M)) := by
  have hpos : 1 < 2 * M := by linarith
  have peak (m : ℝ) (hm : 1 < m) : Real.sqrt (1 + 1 / remaining m) = m := by
    unfold remaining
    rw [one_div_one_div, add_sub_cancel, Real.sqrt_sq (by linarith : 0 ≤ m)]
  dsimp only
  constructor
  · unfold remaining
    exact one_div_pos.mpr (by nlinarith)
  · rw [peak _ hM, peak _ hpos]
    ring

end VortexTube.Shear
```
