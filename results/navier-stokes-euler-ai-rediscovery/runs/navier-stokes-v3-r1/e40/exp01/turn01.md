```lean
noncomputable def galerkinTailRate (ν N C : ℝ) : ℝ :=
  2 * C^2 / ν - ν * N^2 / 8

noncomputable def galerkinBlockRate (a b d : ℝ) : ℝ :=
  (a + d + Real.sqrt ((a - d)^2 + 4*b^2)) / 2

theorem galerkin_tail_bound {ν N C X Y q : ℝ} (hν : 0 < ν)
    (hgap : N^2 * X^2 ≤ Y^2) (hq : q ≤ C * X * Y) :
    q - ν/4 * Y^2 ≤ galerkinTailRate ν N C * X^2 := by
  have hy : C * X * Y ≤ 2*C^2/ν * X^2 + ν/8 * Y^2 := calc
    C * X * Y ≤ (2*C^2*X^2 + ν^2/8*Y^2)/ν :=
      (le_div_iff₀ hν).2 (by nlinarith only [sq_nonneg (4*C*X - ν*Y)])
    _ = _ := by field_simp [hν.ne'] <;> ring
  unfold galerkinTailRate
  nlinarith only [hq, hy, mul_le_mul_of_nonneg_left hgap hν.le]

theorem galerkin_two_block (a b d L H : ℝ) :
    a*L^2 + 2*b*L*H + d*H^2 ≤ galerkinBlockRate a b d * (L^2 + H^2) := by
  let r := Real.sqrt ((a-d)^2 + 4*b^2)
  have hr : r^2 = (a-d)^2 + 4*b^2 := Real.sq_sqrt (by positivity)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  let z := (a-d)*(L^2-H^2) + 4*b*L*H
  have hz : z^2 ≤ (r*(L^2+H^2))^2 := by
    rw [mul_pow, hr]
    dsimp only [z]
    nlinarith only [sq_nonneg ((a-d)*(2*L*H) - 2*b*(L^2-H^2))]
  have hz' : z ≤ r*(L^2+H^2) := by
    by_contra! h
    have hn : 0 ≤ r*(L^2+H^2) := mul_nonneg hr₀ (by positivity)
    have hp : 0 < z + r*(L^2+H^2) := by linarith only [h, hn]
    nlinarith only [hz, mul_pos (sub_pos.mpr h) hp]
  change _ ≤ (a+d+r)/2 * (L^2+H^2)
  dsimp only [z] at hz'
  nlinarith only [hz']

theorem galerkin_split_bound {ν N C a b L H J Y qL cross qH : ℝ}
    (hν : 0 < ν) (hb : 0 ≤ b) (hL : 0 ≤ L) (hJ : J ≤ H)
    (hlow : qL ≤ a*L^2) (hcouple : cross ≤ b*L*J)
    (hhigh : qH ≤ C*H*Y) (hgap : N^2*H^2 ≤ Y^2) :
    qL + 2*cross + (qH - ν/4*Y^2) ≤
      galerkinBlockRate a b (galerkinTailRate ν N C) * (L^2+H^2) := by
  have ht := galerkin_tail_bound hν hgap hhigh
  have hc := hcouple.trans (mul_le_mul_of_nonneg_left hJ (mul_nonneg hb hL))
  calc
    _ ≤ a*L^2 + 2*b*L*H + galerkinTailRate ν N C * H^2 := by
      nlinarith only [hlow, hc, ht]
    _ ≤ _ := galerkin_two_block _ _ _ _ _

theorem galerkin_full_residual_rate {ν σ X Y R c Q E' : ℝ} (hν : 0 < ν)
    (hlinear : Q - ν/4 * Y^2 ≤ σ * X^2)
    (hsmall : c*X ≤ ν/4)
    (henergy : E'/2 ≤ Q - ν*Y^2 + c*X*Y^2 + R*Y) :
    E'/2 + ν/4 * Y^2 ≤ σ*X^2 + R^2/ν := by
  have hres : R*Y - ν/4*Y^2 ≤ R^2/ν :=
    (le_div_iff₀ hν).2 (by nlinarith only [sq_nonneg (R - ν/2*Y)])
  nlinarith only [hlinear, henergy, hres, mul_le_mul_of_nonneg_right hsmall (sq_nonneg Y)]
```
