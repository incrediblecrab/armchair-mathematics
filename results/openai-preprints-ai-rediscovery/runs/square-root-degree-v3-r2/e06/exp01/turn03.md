```lean
private def bernV (u : ℝ) : ℝ := ((1 + 2*u)^5 - 1)/2

private def bernA (h X Y : ℝ) : ℝ :=
  17*h^2 - 18*(X-3*Y)*h + 9*(X^2-10*X*Y+5*Y^2)

private def bernB (h X Y : ℝ) : ℝ :=
  17*h^2 - 18*(3*X-Y)*h + 9*(5*X^2-10*X*Y+Y^2)

private def bernGap (u h X Y : ℝ) : ℝ :=
  64*bernV u*(1+bernV u)*h^5 -
    bernV u*X*(bernA h X Y)^2 - (1+bernV u)*Y*(bernB h X Y)^2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem bern_halves (u a b : ℝ) (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ bernGap u (2*(a+b)) ((1+u)*a) (u*(a+2*b)) ∧
    0 ≤ bernGap u (2*(a+b)) ((1+u)*(a+2*b)) (u*a) := by
  constructor <;> unfold bernGap bernA bernB bernV <;> ring_nf <;> positivity

private theorem bern_quintic_ellipse (u s : ℝ) (hu : 0 ≤ u) (hs : 0 ≤ s)
    (ht : s ≤ 1) :
    0 ≤ bernGap u 1 ((1+u)*s) (u*(1-s)) := by
  by_cases hm : s ≤ 1/2
  · have hb : 0 ≤ 1/2 - s := by linarith
    have H := (bern_halves u s (1/2-s) hu hs hb).1
    convert H using 1 <;> congr 1 <;> ring
  · have ha : 0 ≤ 1-s := by linarith
    have hb : 0 ≤ s-1/2 := by linarith
    have H := (bern_halves u (1-s) (s-1/2) hu ha hb).2
    convert H using 1 <;> congr 1 <;> ring
```
