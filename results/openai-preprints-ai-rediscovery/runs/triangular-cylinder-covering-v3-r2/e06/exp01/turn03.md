```lean
namespace AdaptedBox

def gram (d e f a b c x y z : ℝ) : ℝ :=
  d*x^2 + e*y^2 + f*z^2 + 2*a*x*y + 2*b*x*z + 2*c*y*z

def cof (a b c x y z : ℝ) : ℝ :=
  gram (1-c^2) (1-b^2) (1-a^2) (b*c-a) (a*c-b) (a*b-c) x y z

theorem affine_cube_certificate (d e f a b c : ℝ)
    (hd : d ≤ 1) (he : e ≤ 1) (hf : f ≤ 1)
    (hG : ∀ x y z : ℝ, x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 →
      0 < gram d e f a b c x y z) :
    (∀ x y z : ℝ, x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 →
      0 < gram 1 1 1 (-a/2) (-b/2) (-c/2) x y z) ∧
    (∀ x y z : ℝ, gram d e f a b c x y z = 1 →
      (Real.pi * Real.sqrt 3 / 8) * 4 ≤
        Real.pi * Real.sqrt (cof (-a/2) (-b/2) (-c/2) x y z)) := by
  have hpad (x y z : ℝ) :
      gram d e f a b c x y z ≤ gram 1 1 1 a b c x y z := by
    unfold gram
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg x),
      mul_nonneg (sub_nonneg.mpr he) (sq_nonneg y),
      mul_nonneg (sub_nonneg.mpr hf) (sq_nonneg z)]
  have hp (x y z : ℝ) (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
      0 < gram 1 1 1 a b c x y z := lt_of_lt_of_le (hG _ _ _ h) (hpad _ _ _)
  have hn (x y z : ℝ) : 0 ≤ gram 1 1 1 a b c x y z := by
    by_cases h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0
    · exact (hp _ _ _ h).le
    · push_neg at h
      simp [gram, h.1, h.2.1, h.2.2]
  constructor
  · intro x y z h
    have hsum : 2 * gram 1 1 1 (-a/2) (-b/2) (-c/2) x y z =
        gram 1 1 1 a b c (-y) x 0 + gram 1 1 1 a b c (-z) 0 x +
        gram 1 1 1 a b c 0 (-z) y := by unfold gram; ring
    rcases h with hx | hy | hz
    · linarith only [hsum, hp (-y) x 0 (Or.inr (Or.inl hx)), hn (-z) 0 x, hn 0 (-z) y]
    · linarith only [hsum, hp (-y) x 0 (Or.inl (neg_ne_zero.mpr hy)), hn (-z) 0 x,
        hn 0 (-z) y]
    · linarith only [hsum, hn (-y) x 0, hp (-z) 0 x (Or.inl (neg_ne_zero.mpr hz)),
        hn 0 (-z) y]
  · let A := 1-a^2
    let B := 1-b^2
    let C := c-a*b
    have hA : 0 < A := by
      have hh := hp (-a) 1 0 (Or.inr (Or.inl one_ne_zero))
      dsimp [A, gram] at *
      nlinarith only [hh]
    have hs (u v : ℝ) : 0 ≤ A*u^2 + 2*C*u*v + B*v^2 := by
      have hh := hn (-a*u-b*v) u v
      dsimp [A, B, C, gram] at *
      nlinarith only [hh]
    have hdet : 0 ≤ A*B-C^2 := by
      by_contra! h
      nlinarith only [mul_neg_of_pos_of_neg hA h, hs (-C) A]
    intro x y z hunit
    have hco : 0 ≤ cof a b c x y z := by
      have hh := add_nonneg (hs (z-b*x) (a*x-y)) (mul_nonneg hdet (sq_nonneg x))
      dsimp [A, B, C, cof, gram] at hh ⊢
      nlinarith only [hh]
    have hid : 4 * cof (-a/2) (-b/2) (-c/2) x y z =
        3 * gram 1 1 1 a b c x y z + cof a b c x y z := by
      unfold cof gram
      ring
    have hq : (3:ℝ)/4 ≤ cof (-a/2) (-b/2) (-c/2) x y z := by
      linarith only [hid, hco, hunit, hpad x y z]
    have hm := Real.sqrt_le_sqrt hq
    rw [Real.sqrt_div (by norm_num), show Real.sqrt (4:ℝ) = 2 by norm_num] at hm
    linarith only [mul_le_mul_of_nonneg_left hm Real.pi_pos.le]

end AdaptedBox
```
