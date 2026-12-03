```lean
-- In normalized coordinates the comparison tetrahedron has right boundary
-- X=(1+s)(1-t). The horizontal projection of its certificate ball is this disk.
theorem capDisk_support (x y s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/6)
    (hd : (x-s/4)^2 + (y-s/4)^2 ≤ (1/2+s/4)^2) :
    4*x/3 + |y| ≤ 1 := by
  have aux (u v R : ℝ) (hR : 0 ≤ R) (h : u^2+v^2 ≤ R^2) :
      4*u+3*v ≤ 5*R := by
    by_contra! hh
    have hc := mul_pos (show 0 < 4*u+3*v-5*R by linarith)
      (show 0 < 4*u+3*v+5*R by linarith)
    nlinarith [sq_nonneg (3*u-4*v)]
  have hR : 0 ≤ 1/2+s/4 := by linarith
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    linarith [aux (x-s/4) (y-s/4) (1/2+s/4) hR hd]
  · rw [abs_of_nonpos hy]
    have hn : (x-s/4)^2 + (-(y-s/4))^2 ≤ (1/2+s/4)^2 := by
      simpa only [neg_sq] using hd
    linarith [aux (x-s/4) (-(y-s/4)) (1/2+s/4) hR hn]

-- Coefficient r is the weight of the added apex (1-a+e, a*f, a).
-- These three inequalities say the remaining point lies in the old triangular
-- face: its scaled barycentric coordinates are all nonnegative.
theorem capDisk_face_fill (a f t x y r s : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1/7) (hf : |f| ≤ 1)
    (hr : 0 ≤ r) (ht : (1-a)*r ≤ 1-t) (hx : 1-t ≤ x)
    (hs : 0 ≤ s) (hs' : s ≤ 1/6)
    (hd : (x-s/4)^2 + (y-s/4)^2 ≤ (1/2+s/4)^2) :
    0 ≤ (1-t)-(1-a)*r ∧
    0 ≤ t+y-a*(1+f)*r ∧ 0 ≤ t-y-a*(1-f)*r := by
  have hxy := capDisk_support x y s hs hs' hd
  have hsmall := mul_le_mul_of_nonneg_right
    (show 6*a ≤ 1-a by linarith) hr
  have hfr := abs_le.mp hf
  have har := mul_nonneg ha hr
  have hp := mul_le_mul_of_nonneg_left (show 1+f ≤ 2 by linarith [hfr.2]) har
  have hm := mul_le_mul_of_nonneg_left (show 1-f ≤ 2 by linarith [hfr.1]) har
  exact ⟨by linarith, by nlinarith [neg_le_abs y], by nlinarith [le_abs_self y]⟩
```
