```lean
namespace VortexTube.Shear

-- X(q,b,c,t) = (q,b,c + √ε f(q/ε)), with ε' = -1.
-- Its Jacobian is one. The transported line field is ∂q X.
def speedProfile (f df : ℝ → ℝ) (y : ℝ) : ℝ := y * df y - f y / 2

theorem height_time {ε f df : ℝ → ℝ} {q t : ℝ} (he : 0 < ε t)
    (ht : HasDerivAt ε (-1) t)
    (hf : HasDerivAt f (df (q / ε t)) (q / ε t)) :
    HasDerivAt (fun s => Real.sqrt (ε s) * f (q / ε s))
      (speedProfile f df (q / ε t) / Real.sqrt (ε t)) t := by
  have ha : HasDerivAt (fun s => q / ε s) ((q / ε t) / ε t) t := by
    convert (hasDerivAt_const t q).div ht he.ne' using 1 <;> first | rfl | (field_simp; ring)
  have alg (r u y a b : ℝ) (hr : r ≠ 0) (hu : r ^ 2 = u) :
      (y * b - a / 2) / r = -1 / (2 * r) * a + r * (b * (y / u)) := by
    subst u
    field_simp
    <;> ring
  convert (ht.sqrt he.ne').mul (hf.comp t ha) using 1
  dsimp only [speedProfile, Function.comp_apply]
  linear_combination alg (Real.sqrt (ε t)) (ε t) (q / ε t)
    (f (q / ε t)) (df (q / ε t)) (Real.sqrt_pos.2 he).ne' (Real.sq_sqrt he.le)

theorem height_label {e q : ℝ} {f df : ℝ → ℝ} (he : 0 < e)
    (hf : HasDerivAt f (df (q / e)) (q / e)) :
    HasDerivAt (fun p => Real.sqrt e * f (p / e)) (df (q / e) / Real.sqrt e) q := by
  have ha : HasDerivAt (fun p : ℝ => p / e) (1 / e) q := (hasDerivAt_id q).div_const e
  have alg (r u b : ℝ) (hr : r ≠ 0) (hu : r ^ 2 = u) :
      b / r = r * (b * (1 / u)) := by
    subst u
    field_simp
    <;> ring
  convert (hf.comp q ha).const_mul (Real.sqrt e) using 1
  exact alg _ _ _ (Real.sqrt_pos.2 he).ne' (Real.sq_sqrt he.le)

-- For |df| ≤ 1 and df(0)=1 this is the exact peak of |∂q X|².
theorem peak_sq (e b : ℝ) (he : 0 < e) (hb : |b| ≤ 1) :
    1 + (b / Real.sqrt e) ^ 2 ≤ 1 + 1 / e := by
  rw [div_pow, Real.sq_sqrt he.le]
  have hb' : b ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg b) hb 2
    simpa only [sq_abs, one_pow] using h
  exact add_le_add_left (div_le_div_of_nonneg_right hb' he.le) 1

def remaining (M : ℝ) : ℝ := 1 / (M ^ 2 - 1)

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
  unfold remaining
  rw [show (2 * M) ^ 2 = 4 * M ^ 2 by ring]
  field_simp [h₀.ne', h₁.ne']
  <;> ring

end VortexTube.Shear
```
