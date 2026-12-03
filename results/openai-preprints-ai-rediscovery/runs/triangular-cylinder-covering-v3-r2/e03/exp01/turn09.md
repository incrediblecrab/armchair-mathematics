```lean
-- Work at b=1: the stretch diag(b,b,1) multiplies the area transverse
-- to an old unit axis v by b²/‖diag(b,b,1)v‖ ≥ b when b ≥ 1.
-- In the translated ball, D/√2 is the signed distance to the layer
-- X+t=1+e*r. The marginal of 1-t has midpoint p and half-length w;
-- the marginals of (t±Y)/2 have half-length sqrt(3)*w/2.
theorem capSlice_endpoint_bounds (e r : ℝ)
    (he : 0 ≤ e) (he' : e ≤ 1/32) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let R := 1/2 + e/4
    let D := 1/2 + e*r - e/4
    let p := 1/2 - D/2
    let w := Real.sqrt (2*R^2-D^2)/2
    let l := p-w
    let m := (1-p+e/4)/2 - Real.sqrt 3*w/2
    let n := (1-p-e/4)/2 - Real.sqrt 3*w/2
    0 < w ∧ 0 ≤ m ∧ 0 ≤ n ∧
      (r ≤ p+w → r+4*max l 0 ≤ 5*m ∧ r+4*max l 0 ≤ 5*n) := by
  let R := 1/2 + e/4
  let D := 1/2 + e*r - e/4
  let w := Real.sqrt (2*R^2-D^2)/2
  have her : e*r ≤ e := by simpa using mul_le_mul_of_nonneg_left hr' he
  have hD₁ : 63/128 ≤ D := by dsimp [D]; linarith [mul_nonneg he hr]
  have hD₂ : D ≤ 67/128 := by dsimp [D]; linarith
  have hR₁ : 1/2 ≤ R := by dsimp [R]; linarith
  have hR₂ : R ≤ 65/128 := by dsimp [R]; linarith
  have hs : (15/32:ℝ)^2 ≤ 2*R^2-D^2 := by
    nlinarith only [sq_le_sq' (by linarith : -(67/128:ℝ) ≤ D) hD₂,
      sq_le_sq' (by linarith : -(R:ℝ) ≤ 1/2) hR₁]
  have hs' : 2*R^2-D^2 ≤ (17/32:ℝ)^2 := by
    nlinarith only [sq_le_sq' (by linarith : -(65/128:ℝ) ≤ R) hR₂,
      sq_le_sq' (by linarith : -D ≤ 63/128) hD₁]
  have hw₁ : 15/64 ≤ w := by
    have hh := Real.sqrt_le_sqrt hs
    rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 15/32)] at hh
    dsimp [w]; linarith
  have hw₂ : w ≤ 17/64 := by
    have hh := Real.sqrt_le_sqrt hs'
    rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 17/32)] at hh
    dsimp [w]; linarith
  have hroot : Real.sqrt 3 ≤ 7/4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hw₃ := mul_le_mul_of_nonneg_right hroot (show 0 ≤ w by linarith)
  change 0 < w ∧ 0 ≤ (1-(1/2-D/2)+e/4)/2-Real.sqrt 3*w/2 ∧
    0 ≤ (1-(1/2-D/2)-e/4)/2-Real.sqrt 3*w/2 ∧ _
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  change r ≤ 1/2-D/2+w → _
  intro hu
  have hl : max (1/2-D/2-w) 0 ≤ 5/256 := max_le (by linarith) (by norm_num)
  change r+4*max (1/2-D/2-w) 0 ≤ 5*((1-(1/2-D/2)+e/4)/2-Real.sqrt 3*w/2) ∧
    r+4*max (1/2-D/2-w) 0 ≤ 5*((1-(1/2-D/2)-e/4)/2-Real.sqrt 3*w/2)
  constructor <;> linarith
```
