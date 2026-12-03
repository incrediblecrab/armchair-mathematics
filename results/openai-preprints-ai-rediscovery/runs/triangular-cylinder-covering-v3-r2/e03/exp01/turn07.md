```lean
-- In the shifted comparison ball, x is the normalized horizontal coordinate
-- and d is the layer height. This bound ensures a real transverse chord,
-- uniformly in the physical aspect ratio b >= 1.
theorem capShift_chord (s x d : ℝ) (hs : 0 ≤ s)
    (hx : 2*s ≤ x) (hx' : x ≤ 1-2*s) (hd : 0 ≤ d) (hd' : d ≤ 21/20) :
    |1+s*d-(1+s/2)*x-s/2| ≤ Real.sqrt (1-x^2) := by
  have h₁ := mul_le_mul_of_nonneg_left
    (show -(1:ℝ) ≤ d-(x+1)/2 by linarith) hs
  have h₂ := mul_le_mul_of_nonneg_left
    (show d-(x+1)/2 ≤ 1 by linarith) hs
  have h₃ := mul_le_mul (show s ≤ x-s by linarith)
    (show s ≤ 1-x by linarith) hs (show 0 ≤ x-s by linarith)
  have hc : (1-x+s)^2 ≤ 1-x^2 := by nlinarith only [h₃, sq_nonneg s]
  calc
    |1+s*d-(1+s/2)*x-s/2| ≤ 1-x+s := abs_le.mpr
      ⟨by nlinarith only [h₁,hx',hs], by nlinarith only [h₂]⟩
    _ ≤ Real.sqrt (1-x^2) := by
      have h := Real.sq_sqrt (show 0 ≤ 1-x^2 by linarith [sq_nonneg (1-x+s)])
      nlinarith [Real.sqrt_nonneg (1-x^2), sq_nonneg ((1-x+s)-Real.sqrt (1-x^2)),
        mul_self_le_mul_self_iff (show 0 ≤ 1-x+s by linarith)
          (Real.sqrt_nonneg (1-x^2))]

-- Transfer the ideal roof tests to the translated, enlarged comparison ball.
-- X and V here are twice the original normalized horizontal coordinates.
theorem capShift_transfer (s a f x v d : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ 1/4) (ha : a ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hv : x^2+v^2 ≤ 1) (hd : 0 ≤ d)
    (h₀ : (1-a+s)*d ≤ x)
    (h₁ : a*(1+f)*d ≤ 2-x+v) (h₂ : a*(1-f)*d ≤ 2-x-v) :
    let D := (1-4*s)*d
    let X := (1+s/2)*x+s/2
    let V := (1+s/2)*v+s/2
    (1-a+s)*D ≤ X ∧ a*(1+f)*D ≤ 2-X+s*D+V ∧ a*(1-f)*D ≤ 2-X+s*D-V := by
  let D := (1-4*s)*d
  have hnn : 0 ≤ 1-4*s := by linarith
  have hD : 0 ≤ D := mul_nonneg hnn hd
  have hD' : D ≤ d := by dsimp [D]; nlinarith [mul_nonneg hs hd]
  have hL := mul_le_mul_of_nonneg_left hD' (show 0 ≤ 1-a+s by linarith)
  have shrink (w k : ℝ) (hw : 1/2 ≤ w) (hk : k ≤ w) :
      (1-4*s)*k ≤ w-2*s := by
    have hh := mul_le_mul_of_nonneg_left hk hnn
    nlinarith only [hh, mul_nonneg hs (sub_nonneg.mpr hw)]
  have hp := shrink (2-x+v) (a*(1+f)*d)
    (by nlinarith only [hv,sq_nonneg (x-1),sq_nonneg (v+1)]) h₁
  have hm := shrink (2-x-v) (a*(1-f)*d)
    (by nlinarith only [hv,sq_nonneg (x-1),sq_nonneg (v-1)]) h₂
  have hvm : 0 ≤ 1-v := by nlinarith only [hv,sq_nonneg x,sq_nonneg (v-1)]
  have hvp : 0 ≤ 1+v := by nlinarith only [hv,sq_nonneg x,sq_nonneg (v+1)]
  have hX := mul_nonneg hs (sub_nonneg.mpr hx')
  have hV₁ := mul_nonneg hs hvm
  have hV₂ := mul_nonneg hs hvp
  have heD := mul_nonneg hs hD
  dsimp only [D] at hL heD
  dsimp only
  exact ⟨by nlinarith only [hL,h₀,hs,mul_nonneg hs hx],
    by nlinarith only [hp,hX,hV₂,heD,hs],
    by nlinarith only [hm,hX,hV₁,heD]⟩
```
