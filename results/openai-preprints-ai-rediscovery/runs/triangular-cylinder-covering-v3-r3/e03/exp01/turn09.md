```lean
private def fanInTet (x y z : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z ≤ 1

-- The two outer scores are positive multiples of s*a-y-s*z and
-- t*b-x-t*z; the central score is zero. No condition on the ratio
-- of the two positive multipliers is needed.
lemma fan_outer_inscribed {s t a b x y z : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hfit : a+t*b ≤ 1)
    (hv : fanInTet x y z) :
    let X := t*b+a*x
    let Y := s*a*y
    let Z := a*z
    fanInTet X Y Z ∧ 0 ≤ s*a-Y-s*Z ∧ t*b-X-t*Z ≤ 0 := by
  obtain ⟨hx,hy,hz,hxyz⟩ := hv
  dsimp only
  have hscale : s*a*y ≤ a*y := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) (mul_nonneg ha hy)]
  constructor
  · refine ⟨add_nonneg (mul_nonneg ht hb) (mul_nonneg ha hx),
      mul_nonneg (mul_nonneg hs.1 ha) hy, mul_nonneg ha hz, ?_⟩
    nlinarith only [hfit, hscale, mul_nonneg ha (sub_nonneg.mpr hxyz)]
  · constructor
    · have h : 0 ≤ 1-y-z := by linarith only [hx,hxyz]
      nlinarith only [mul_nonneg (mul_nonneg hs.1 ha) h]
    · nlinarith only [mul_nonneg ha hx, mul_nonneg ht (mul_nonneg ha hz)]

lemma fan_central_inscribed {s t a b c d x y z : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : d ∈ Icc (0 : ℝ) (min a b))
    (hc : c ∈ Icc (0 : ℝ) 1) (he : c = s*(a-d)+t*(b-d)+d)
    (hv : fanInTet x y z) :
    let X := t*(b-d)+(1-c)*x
    let Y := s*(a-d)+(1-c)*y
    let Z := d+(1-c)*z
    fanInTet X Y Z ∧ s*a-Y-s*Z ≤ 0 ∧ t*b-X-t*Z ≤ 0 := by
  obtain ⟨hx,hy,hz,hxyz⟩ := hv
  have hq := sub_nonneg.mpr hc.2
  have had := sub_nonneg.mpr (hd.2.trans (min_le_left a b))
  have hbd := sub_nonneg.mpr (hd.2.trans (min_le_right a b))
  dsimp only
  constructor
  · refine ⟨add_nonneg (mul_nonneg ht hbd) (mul_nonneg hq hx),
      add_nonneg (mul_nonneg hs had) (mul_nonneg hq hy),
      add_nonneg hd.1 (mul_nonneg hq hz), ?_⟩
    nlinarith only [he, mul_nonneg hq (sub_nonneg.mpr hxyz)]
  · constructor
    · nlinarith only [mul_nonneg hq hy, mul_nonneg hs (mul_nonneg hq hz)]
    · nlinarith only [mul_nonneg hq hx, mul_nonneg ht (mul_nonneg hq hz)]

-- Directional brightness of diag(1,s,1) applied to the coordinate
-- tetrahedron, divided by the common constant in the brightness formula.
-- The conclusion is relative to the *same* direction on the full body,
-- so it survives an arbitrary nonsingular affine change of tetrahedron.
lemma fan_compressed_brightness {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (x y z : ℝ) :
    s*(abs (x+y+z) + abs x + abs y + abs z) ≤
      abs (s*x+y+s*z) + s*abs x + abs y + s*abs z := by
  have he : s*(x+y+z) = (s*x+y+s*z) - (1-s)*y := by ring
  have h := abs_sub (s*x+y+s*z) ((1-s)*y)
  rw [← he, abs_mul, abs_of_nonneg hs.1, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hs.2)] at h
  linarith only [h]
```
