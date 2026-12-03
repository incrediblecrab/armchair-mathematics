```lean
namespace FixedParityTriangle

noncomputable def blockEnergy (n : ℕ) (m v : ℝ) : ℝ :=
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
    rw [pow_succ m j]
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

private theorem sq_cap {x r : ℝ} (hx : 0 ≤ x) (h : x ≤ r) : x^2 ≤ r^2 := by
  simpa [pow_two] using mul_self_le_mul_self hx h

private theorem small_cap (n : ℕ) (m v : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 2/3) :
    blockEnergy n m v ≤ v^2/4 := by
  have hs : (((0:ℕ):ℝ)+2)*m^2 ≤ ((0:ℕ):ℝ)+1 := by
    norm_num
    linarith only [sq_cap hm hm']
  have hh := block_cap (Nat.zero_le n) hm (by linarith) hs (le_refl |v|)
  simpa [blockEnergy, div_pow, sq_abs, show (2:ℝ)^2 = 4 by norm_num] using hh

theorem all_negative_bound (a b c : ℕ) (m : ℝ) (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (x y z : ℝ) (hx : x = m^(a+1)) (hy : y = m^(b+1)) (hz : z = m^(c+1))
    (hfix : 2*m = 1 - x*y - y*z - z*x) :
    blockEnergy a m (y+z) + blockEnergy b m (z+x) + blockEnergy c m (x+y) ≤ 1/2 := by
  have cap (n : ℕ) : 0 ≤ m^(n+1) ∧ m^(n+1) ≤ m := by
    constructor
    · positivity
    · simpa using (pow_le_pow_of_le_one hm hm1 (Nat.succ_le_succ (Nat.zero_le n)) :
          m^(n+1) ≤ m^1)
  obtain ⟨x0,xm⟩ := hx ▸ cap a
  obtain ⟨y0,ym⟩ := hy ▸ cap b
  obtain ⟨z0,zm⟩ := hz ▸ cap c
  have mh : m ≤ 2/3 := by
    linarith only [hfix, mul_nonneg x0 y0, mul_nonneg y0 z0, mul_nonneg z0 x0]
  nlinarith only [small_cap a m (y+z) hm mh, small_cap b m (z+x) hm mh,
    small_cap c m (x+y) hm mh, hfix, sq_cap x0 xm, sq_cap y0 ym, sq_cap z0 zm,
    mul_nonneg hm (sub_nonneg.mpr mh)]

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
  nlinarith only [hq, h, sq_cap (by norm_num : (0:ℝ) ≤ 5/8) h.le]

theorem negative_xy_large_z_bound (a b c : ℕ) (m x y z : ℝ)
    (hm : 0 ≤ m) (hm1 : m < 1)
    (x0 : 0 ≤ x) (xm : x ≤ m) (y0 : 0 ≤ y) (ym : y ≤ m)
    (z0 : 0 ≤ z) (zm2 : z ≤ m^2) (hfix : 2*m = 1-x*y+y*z+z*x) :
    blockEnergy a m (z-y) + blockEnergy b m (z-x) + blockEnergy c m (x+y) ≤ 1/2 := by
  have mh : m ≤ 2/3 := by
    linarith only [negative_xy_large_z_bias m x y z hm hm1 x0 xm y0 ym z0 zm2 hfix]
  have zm : z ≤ m := by nlinarith only [zm2,mul_nonneg hm (sub_nonneg.mpr hm1.le)]
  nlinarith only [small_cap a m (z-y) hm mh, small_cap b m (z-x) hm mh,
    small_cap c m (x+y) hm mh, hfix, sq_cap x0 xm, sq_cap y0 ym, sq_cap z0 zm,
    mul_nonneg hm (sub_nonneg.mpr mh)]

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
    (add_le_add_left h.le 1) (by norm_num : (0:ℝ) ≤ 25/33+1) (mul_self_nonneg m)
  nlinarith only [hlow, hq]

theorem negative_xy_single_z_bound (a b : ℕ) (m x y : ℝ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : 0 ≤ m) (hm1 : m < 1)
    (x0 : 0 ≤ x) (xm : x ≤ m^2) (y0 : 0 ≤ y) (ym : y ≤ m^3)
    (hfix : 2*m = 1-x*y+y*m+m*x) :
    blockEnergy a m (m-y) + blockEnergy b m (m-x) + blockEnergy 0 m (x+y) ≤ 1/2 := by
  have mh := negative_xy_single_z_bias m x y hm hm1 xm ym hfix
  have m2 : m^2 ≤ 3/5 := by linarith only [sq_cap hm mh]
  have m2m : m^2 ≤ m := by nlinarith only [mul_nonneg hm (sub_nonneg.mpr hm1.le)]
  have ym' : y ≤ m^2 := by
    nlinarith only [ym, mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hm1.le)]
  have cap (n : ℕ) (hn : 1 ≤ n) (w : ℝ) (w0 : 0 ≤ w) (wm : w ≤ m^2) :
      blockEnergy n m (m-w) ≤ (6/5)*(16/25-w)/4 := by
    have step : (((1:ℕ):ℝ)+2)*m^2 ≤ ((1:ℕ):ℝ)+1 := by norm_num; linarith
    have hw : w ≤ 3/5 := wm.trans m2
    have hmw : 0 ≤ m-w := sub_nonneg.mpr (wm.trans m2m)
    have h1 := block_cap hn hm hm1.le step (le_of_eq (abs_of_nonneg hmw))
    have h2 := sq_cap hmw (show m-w ≤ 4/5-w by linarith only [mh])
    simp only [blockEnergy, Nat.cast_one, pow_one] at h1 ⊢
    nlinarith only [h1,h2, mul_nonneg w0 (sub_nonneg.mpr hw),
      mul_nonneg (show 0 ≤ 3/5-m^2 by linarith only [m2]) (sq_nonneg (m-w))]
  have hs : x+y ≤ 6/5 := by linarith only [xm,ym',m2]
  have hz : (x+y)^2 ≤ (6/5)*(x+y) := by
    nlinarith only [mul_nonneg (add_nonneg x0 y0) (sub_nonneg.mpr hs)]
  have h0 : blockEnergy 0 m (x+y) = (x+y)^2/4 := by simp [blockEnergy]; ring
  rw [h0]
  linarith only [cap a ha y y0 ym', cap b hb x x0 xm, hz]

theorem negative_xy_bound (a b c : ℕ) (m : ℝ) (hm : 0 ≤ m) (hm1 : m < 1)
    (x y z : ℝ) (hx : x = m^(a+1)) (hy : y = m^(b+1)) (hz : z = m^(c+1))
    (hfix : 2*m = 1-x*y+y*z+z*x) :
    blockEnergy a m (z-y) + blockEnergy b m (z-x) + blockEnergy c m (x+y) ≤ 1/2 := by
  have pc (k n : ℕ) (h : k ≤ n) : m^n ≤ m^k := pow_le_pow_of_le_one hm hm1.le h
  have x0 : 0 ≤ x := hx ▸ pow_nonneg hm _
  have y0 : 0 ≤ y := hy ▸ pow_nonneg hm _
  by_cases hc : c = 0
  · subst c
    simp only [zero_add, pow_one] at hz
    subst z
    have ha : 1 ≤ a := by
      by_contra! h
      have : a = 0 := by omega
      simp [this] at hx
      rw [hx] at hfix
      nlinarith only [hfix, sq_pos_of_pos (sub_pos.mpr hm1)]
    have hb : 1 ≤ b := by
      by_contra! h
      have : b = 0 := by omega
      simp [this] at hy
      rw [hy] at hfix
      nlinarith only [hfix, sq_pos_of_pos (sub_pos.mpr hm1)]
    by_cases hb2 : 2 ≤ b
    · exact negative_xy_single_z_bound a b m x y ha hb hm hm1 x0
        (hx ▸ pc 2 _ (by omega)) y0 (hy ▸ pc 3 _ (by omega)) hfix
    by_cases ha2 : 2 ≤ a
    · have h := negative_xy_single_z_bound b a m y x hb ha hm hm1 y0
        (hy ▸ pc 2 _ (by omega)) x0 (hx ▸ pc 3 _ (by omega)) (by linarith only [hfix])
      simpa only [add_comm y x, add_comm (blockEnergy b _ _) (blockEnergy a _ _)] using h
    have ea : a = 1 := by omega
    have eb : b = 1 := by omega
    rw [ea] at hx
    rw [eb] at hy
    rw [hx,hy] at hfix
    change 2*m = 1 - m^2*m^2 + m^2*m + m*m^2 at hfix
    have hp : 0 < 1+m := by linarith only [hm]
    have hq : 0 < 1-m^2 := by nlinarith only [mul_pos (sub_pos.mpr hm1) hp]
    have hu := mul_pos (sq_pos_of_pos (sub_pos.mpr hm1)) hq
    have he : (1-m)^2*(1-m^2) = 0 := calc
      _ = (1-m^2*m^2+m^2*m+m*m^2)-2*m := by ring
      _ = 0 := sub_eq_zero.mpr hfix.symm
    exact False.elim ((ne_of_gt hu) he)
  · exact negative_xy_large_z_bound a b c m x y z hm hm1 x0
      (by rw [hx]; simpa using pc 1 (a+1) (by omega)) y0
      (by rw [hy]; simpa using pc 1 (b+1) (by omega)) (hz ▸ pow_nonneg hm _)
      (hz ▸ pc 2 _ (by omega)) hfix

theorem triangle_charge (g h k u v w D : ℝ)
    (he : g^2+h^2+k^2 ≤ 1/2)
    (huv : u^2+v^2 ≤ D) (hvw : v^2+w^2 ≤ D) (hwu : w^2+u^2 ≤ D) :
    (g*u+h*v+k*w)^2 ≤ 3*D/4 := by
  have hs : 0 ≤ u^2+v^2+w^2 := by positivity
  have hc : (g*u+h*v+k*w)^2 ≤ (g^2+h^2+k^2)*(u^2+v^2+w^2) := by
    nlinarith only [sq_nonneg (g*v-h*u), sq_nonneg (g*w-k*u), sq_nonneg (h*w-k*v)]
  linarith only [hc, mul_le_mul_of_nonneg_right he hs, huv, hvw, hwu]

end FixedParityTriangle
```
