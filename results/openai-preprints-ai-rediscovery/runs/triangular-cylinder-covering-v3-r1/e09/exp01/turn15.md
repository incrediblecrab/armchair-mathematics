```lean
-- Three right triangles based at the common corner of a coordinate octant.
-- Their roof forms are A*y+B*z, C*z+D*x, E*x+F*y, with threshold one.
-- A separator for the three roof sides encloses K in a coordinate simplex.
-- The sum of the three base/shadow ratios for that simplex is at least ONE.
private theorem triSep_recip_sum (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2 ≤ a/b + b/a := by
  apply (le_of_mul_le_mul_right (a := a*b) · (mul_pos ha hb))
  field_simp
  nlinarith only [sq_nonneg (a-b)]

theorem triSep_octant_roof_price
    (A B C D E F w v t : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hE : 0 < E) (hF : 0 < F)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (ht : 0 ≤ t) (hs : w+v+t = 1) :
    let X := v*D+t*E
    let Y := w*A+t*F
    let Z := w*B+v*C
    1 ≤ Y*Z/(A*B) + Z*X/(C*D) + X*Y/(E*F) := by
  intro X Y Z
  have hwv := mul_le_mul_of_nonneg_left (triSep_recip_sum C B hC hB) (mul_nonneg hw hv)
  have hvt := mul_le_mul_of_nonneg_left (triSep_recip_sum E D hE hD) (mul_nonneg hv ht)
  have htw := mul_le_mul_of_nonneg_left (triSep_recip_sum F A hF hA) (mul_nonneg ht hw)
  have hid : Y*Z/(A*B) + Z*X/(C*D) + X*Y/(E*F) =
      w^2+v^2+t^2 + w*v*(C/B+B/C) + v*t*(E/D+D/E) + t*w*(F/A+A/F) +
        (t*(F/A))*(v*(C/B)) + (w*(B/C))*(t*(E/D)) + (v*(D/E))*(w*(A/F)) := by
    dsimp only [X,Y,Z]
    field_simp
    ring
  rw [hid]
  have hsq : (w+v+t)^2 = 1 := by rw [hs]; norm_num
  have h₁ : 0 ≤ (t*(F/A))*(v*(C/B)) := by positivity
  have h₂ : 0 ≤ (w*(B/C))*(t*(E/D)) := by positivity
  have h₃ : 0 ≤ (v*(D/E))*(w*(A/F)) := by positivity
  nlinarith only [hwv,hvt,htw,hsq,h₁,h₂,h₃]

theorem triSep_octant_roof_enlargement
    (A B C D E F w v t : ℝ) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (ht : 0 ≤ t) (hs : w+v+t = 1) (x y z : ℝ)
    (h : (v*D+t*E)*x + (w*A+t*F)*y + (w*B+v*C)*z ≤ 1) :
    A*y+B*z ≤ 1 ∨ C*z+D*x ≤ 1 ∨ E*x+F*y ≤ 1 := by
  by_contra! hn
  obtain ⟨h₁,h₂,h₃⟩ := hn
  have hpos : 0 < w*(A*y+B*z-1) + v*(C*z+D*x-1) + t*(E*x+F*y-1) := by
    rcases eq_or_lt_of_le hw with H | H
    · rcases eq_or_lt_of_le hv with H' | H'
      · have ht' : 0 < t := by linarith
        nlinarith only [mul_pos ht' (sub_pos.mpr h₃), H, H',
          mul_eq_zero_of_left H.symm (A*y+B*z-1), mul_eq_zero_of_left H'.symm (C*z+D*x-1)]
      · exact add_pos_of_pos_of_nonneg
          (add_pos_of_nonneg_of_pos (mul_nonneg hw (sub_nonneg.mpr h₁.le))
            (mul_pos H' (sub_pos.mpr h₂))) (mul_nonneg ht (sub_nonneg.mpr h₃.le))
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (mul_pos H (sub_pos.mpr h₁))
          (mul_nonneg hv (sub_nonneg.mpr h₂.le))) (mul_nonneg ht (sub_nonneg.mpr h₃.le))
  linarith only [hpos,h,hs]
```
