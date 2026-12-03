```lean
namespace FixedParityTriangle

-- n counts the other coordinates in a parity block of size n+1.
def blockEnergy (n : ℕ) (m v : ℝ) : ℝ :=
  ((n : ℝ) + 1) * (m ^ n * v / 2) ^ 2

theorem block_cap {m v r : ℝ} {k n : ℕ} (hkn : k ≤ n)
    (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (hstep : ((k : ℝ) + 2) * m^2 ≤ (k : ℝ) + 1)
    (hv : |v| ≤ r) :
    blockEnergy n m v ≤ blockEnergy k m r := by
  have hm2 : m^2 ≤ 1 := by nlinarith [mul_nonneg hm (sub_nonneg.mpr hm1)]
  have dec (j : ℕ) (hj : k ≤ j) :
      blockEnergy (j+1) m r ≤ blockEnergy j m r := by
    have hj' : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hh : ((j : ℝ)+2)*m^2 ≤ (j : ℝ)+1 := by
      nlinarith only [hstep, mul_nonneg (sub_nonneg.mpr hj') (sub_nonneg.mpr hm2)]
    unfold blockEnergy
    push_cast
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (m^j*r/2))]
  have mono : blockEnergy n m r ≤ blockEnergy k m r := by
    induction n, hkn using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact le_trans (dec j hj) ih
  apply le_trans _ mono
  have hvs : v^2 ≤ r^2 := by
    have h := mul_self_le_mul_self (abs_nonneg v) hv
    simpa [← sq, sq_abs] using h
  unfold blockEnergy
  have hn : 0 ≤ (n : ℝ) + 1 := by positivity
  nlinarith only [mul_nonneg hn
    (mul_nonneg (sq_nonneg (m^n)) (sub_nonneg.mpr hvs))]

theorem pow_succ_cap {m : ℝ} (hm : 0 ≤ m) (hm1 : m ≤ 1) (n : ℕ) :
    0 ≤ m^(n+1) ∧ m^(n+1) ≤ m := by
  constructor
  · positivity
  · rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hm hm1 : m^n ≤ 1) hm

-- The constant term is positive and all three pair terms are negative.
theorem all_negative_bound (a b c : ℕ) (m : ℝ) (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (x y z : ℝ) (hx : x = m^(a+1)) (hy : y = m^(b+1)) (hz : z = m^(c+1))
    (hfix : 2*m = 1 - x*y - y*z - z*x) :
    blockEnergy a m (y+z) + blockEnergy b m (z+x) + blockEnergy c m (x+y) ≤ 1/2 := by
  obtain ⟨x0,xm⟩ := hx ▸ pow_succ_cap hm hm1 a
  obtain ⟨y0,ym⟩ := hy ▸ pow_succ_cap hm hm1 b
  obtain ⟨z0,zm⟩ := hz ▸ pow_succ_cap hm hm1 c
  have mh : m ≤ 1/2 := by
    linarith only [hfix, mul_nonneg x0 y0, mul_nonneg y0 z0, mul_nonneg z0 x0]
  have hs : ((0:ℕ):ℝ) + 2 = 2 := by norm_num
  have step : (((0:ℕ):ℝ) + 2)*m^2 ≤ ((0:ℕ):ℝ)+1 := by
    norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr mh) (show 0 ≤ 1/2+m by positivity)]
  have cap (n : ℕ) (v : ℝ) (hv : 0 ≤ v) :
      blockEnergy n m v ≤ (v/2)^2 := by
    simpa [blockEnergy] using
      block_cap (Nat.zero_le n) hm hm1 step (le_of_eq (abs_of_nonneg hv))
  have small (w : ℝ) (w0 : 0 ≤ w) (wm : w ≤ m) : w^2 ≤ m^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr wm) (add_nonneg hm w0)]
  nlinarith only [cap a (y+z) (add_nonneg y0 z0), cap b (z+x) (add_nonneg z0 x0),
    cap c (x+y) (add_nonneg x0 y0), hfix, small x x0 xm, small y y0 ym, small z z0 zm,
    mul_nonneg hm (sub_nonneg.mpr mh), hm]

-- The XY term is negative. If Z has at least two coordinates, z ≤ m².
theorem negative_xy_large_z_bias (m x y z : ℝ) (hm : 0 ≤ m) (hm1 : m < 1)
    (hx : 0 ≤ x) (hxm : x ≤ m) (hy : 0 ≤ y) (hym : y ≤ m)
    (hz : 0 ≤ z) (hzm : z ≤ m^2)
    (hfix : 2*m = 1-x*y+y*z+z*x) : m ≤ 5/8 := by
  have zm : z ≤ m := by
    nlinarith only [hzm, mul_nonneg hm (sub_nonneg.mpr hm1.le)]
  have hh : y*z+z*x-x*y ≤ m*z := by
    by_cases h : x ≤ z
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hym) (sub_nonneg.mpr h),
        mul_nonneg hx (sub_nonneg.mpr zm)]
    · nlinarith only [mul_nonneg hy (sub_nonneg.mpr (le_of_not_ge h)),
        mul_nonneg hz (sub_nonneg.mpr hxm)]
  have hc : 2*m-1 ≤ m^3 := by
    nlinarith only [hfix, hh, mul_nonneg hm (sub_nonneg.mpr hzm)]
  have hq : m^2+m ≤ 1 := by
    by_contra! h
    nlinarith only [hc, mul_pos (sub_pos.mpr hm1) (sub_pos.mpr h)]
  by_contra! h
  nlinarith only [hq, h, mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ m+5/8 by positivity)]

-- With Z a single coordinate, two X coordinates and three Y coordinates
-- suffice to bound the bias, independently of any further coordinates.
theorem negative_xy_single_z_bias (m x y : ℝ) (hm : 0 ≤ m) (hm1 : m < 1)
    (hx : x ≤ m^2) (hy : y ≤ m^3)
    (hfix : 2*m = 1-x*y+y*m+m*x) : m ≤ 25/33 := by
  have h2 : m^2 ≤ m := by nlinarith only [mul_nonneg hm (sub_nonneg.mpr hm1.le)]
  have h3 : m^3 ≤ m := by
    nlinarith only [h2, mul_nonneg hm (sub_nonneg.mpr h2)]
  have prod := mul_le_mul (sub_le_sub_left hx m) (sub_le_sub_left hy m)
    (sub_nonneg.mpr h3) (sub_nonneg.mpr (hx.trans h2))
  have hq : m^2*(1+m) ≤ 1 := by
    by_contra! h
    nlinarith only [hfix, prod, mul_pos (sq_pos_of_pos (sub_pos.mpr hm1)) (sub_pos.mpr h)]
  by_contra! h
  have hlow := mul_le_mul (mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 25/33) h.le)
    (add_le_add_left h.le 1) (by norm_num : (0:ℝ) ≤ 1+25/33) (mul_self_nonneg m)
  nlinarith only [hlow, hq]

end FixedParityTriangle
```
