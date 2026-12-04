```lean
namespace BinaryAF

structure Fit where
  mid : ℝ
  slope : ℝ
  residual : ℝ

noncomputable def loss (L : ℝ) (f : Fit) (v s : ℝ) : ℝ :=
  f.residual + L * (f.mid - v)^2 + L^3 * (f.slope - s)^2 / 12

theorem min_loss {L : ℝ} (hL : 0 ≤ L) (f : Fit) (v s : ℝ) :
    loss L f f.mid f.slope = f.residual ∧ f.residual ≤ loss L f v s := by
  constructor
  · simp [loss]
  · unfold loss
    linarith only [mul_nonneg hL (sq_nonneg (f.mid - v)),
      mul_nonneg (pow_nonneg hL 3) (sq_nonneg (f.slope - s))]

noncomputable def cell (a b : ℝ) : Fit :=
  ⟨(a + b) / 2, b - a, 0⟩

-- Exact integral of the squared affine residual on one unit cell.
theorem cell_loss (a b v s : ℝ) :
    let u := a - (v - s/2)
    let w := b - (v + s/2)
    loss 1 (cell a b) v s = (u^2 + u*w + w^2)/3 := by
  dsimp [loss, cell]
  ring

-- The two child lines extrapolated to the parent midpoint.
noncomputable def valueJump (L : ℝ) (a b : Fit) : ℝ :=
  (b.mid - L/4 * b.slope) - (a.mid + L/4 * a.slope)

noncomputable def detail (L : ℝ) (a b : Fit) : ℝ :=
  L * (valueJump L a b)^2 / 16 + L^3 * (b.slope - a.slope)^2 / 192

noncomputable def merge (L : ℝ) (a b : Fit) : Fit :=
  ⟨(a.mid + b.mid)/2,
   (a.slope + b.slope)/2 + 3 * valueJump L a b / (2*L),
   a.residual + b.residual + detail L a b⟩

set_option maxHeartbeats 800000 in
theorem merge_loss {L : ℝ} (hL : L ≠ 0) (a b : Fit) (v s : ℝ) :
    loss (L/2) a (v - L/4*s) s + loss (L/2) b (v + L/4*s) s =
      loss L (merge L a b) v s := by
  dsimp [loss, merge, detail, valueJump]
  field_simp [hL] <;> ring

-- A(4), ..., A(8) = 0, -1, -3, -4, -6.
theorem four_regression :
    let left := merge 2 (cell 0 (-1)) (cell (-1) (-3))
    let right := merge 2 (cell (-3) (-4)) (cell (-4) (-6))
    left.residual = 1/24 ∧ right.residual = 1/24 ∧
      detail 4 left right = 0 ∧ (merge 4 left right).residual = 1/12 := by
  norm_num [merge, detail, valueJump, cell]

end BinaryAF
```
