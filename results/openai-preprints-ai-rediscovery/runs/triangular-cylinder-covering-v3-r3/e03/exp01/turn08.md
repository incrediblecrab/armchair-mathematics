```lean
private lemma fan_abs_four (s a b c : ℝ) :
    abs (s+a+b+c) ≤ abs s + abs a + abs b + abs c := by
  linarith only [abs_add_le s a, abs_add_le (s+a) b, abs_add_le (s+a+b) c]

lemma fan_three_faces_flux {r f₀ f₁ f₂ f₃ x₀ x₁ x₂ x₃ : ℝ}
    (hs : x₀ + x₁ + x₂ + x₃ = 0)
    (h₁ : r ≤ f₁) (h₂ : r ≤ f₂) (h₃ : r ≤ f₃) :
    r * (abs x₀ + abs x₁ + abs x₂ + abs x₃) ≤
      f₀*abs x₀ + f₁*abs x₁ + f₂*abs x₂ + f₃*abs x₃ +
        abs (f₀*x₀ + f₁*x₁ + f₂*x₂ + f₃*x₃) := by
  let z := f₀*x₀ + f₁*x₁ + f₂*x₂ + f₃*x₃
  have he : (r-f₀)*x₀ = -z + (f₁-r)*x₁ + (f₂-r)*x₂ + (f₃-r)*x₃ := by
    dsimp [z]
    linear_combination r * hs
  have h := fan_abs_four (-z) ((f₁-r)*x₁) ((f₂-r)*x₂) ((f₃-r)*x₃)
  rw [← he] at h
  simp only [abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr h₁),
    abs_of_nonneg (sub_nonneg.mpr h₂), abs_of_nonneg (sub_nonneg.mpr h₃)] at h
  have h₀ := mul_le_mul_of_nonneg_right (le_abs_self (r-f₀)) (abs_nonneg x₀)
  change _ ≤ _ + abs z
  linarith only [h, h₀]

lemma fan_asymmetric_price {p h l r : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hh : 0 ≤ h) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    1/2 ≤ h*(p*l+(1-p)*r) +
      p*(1-min h l)^2 + (1-p)*(1-min h r)^2 := by
  have oneSide (k : ℝ) (hk : 0 ≤ k) :
      1/2 ≤ h*k + (1-min h k)^2 := by
    rcases le_total h k with hle | hle
    · rw [min_eq_left hle]
      nlinarith only [mul_nonneg hh (sub_nonneg.mpr hle), sq_nonneg (h-1/2)]
    · rw [min_eq_right hle]
      nlinarith only [mul_nonneg hk (sub_nonneg.mpr hle), sq_nonneg (k-1/2)]
  nlinarith only [mul_nonneg hp.1 (sub_nonneg.mpr (oneSide l hl)),
    mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr (oneSide r hr))]

-- In the triangular fan quotient the central cell retains fractions
-- h*l, h*r, h*(p*l+(1-p)*r), and p*(2*l-l²)+(1-p)*(2*r-r²)
-- of the four original faces. The central shadow parallel to the
-- common line is a minimum *relative* shadow in every tetrahedron.
lemma fan_central_flux {p h l r x y z w : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hh : h ∈ Icc (0 : ℝ) 1)
    (hl : l ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hs : x+y+z+w = 0) :
    let b := h*(p*l + (1-p)*r)
    let k := p*(2*l-l^2) + (1-p)*(2*r-r^2)
    b*(abs x + abs y + abs z + abs w) ≤
      h*l*abs x + h*r*abs y + b*abs z + k*abs w +
      abs (h*l*x + h*r*y + b*z + k*w) := by
  dsimp only
  let b := h*(p*l+(1-p)*r)
  let k := p*(2*l-l^2)+(1-p)*(2*r-r^2)
  change b*(abs x + abs y + abs z + abs w) ≤
    h*l*abs x + h*r*abs y + b*abs z + k*abs w + abs (h*l*x+h*r*y+b*z+k*w)
  have cap (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : h*a ≤ 2*a-a^2 := by
    nlinarith only [mul_nonneg ha.1 (sub_nonneg.mpr ha.2),
      mul_nonneg ha.1 (sub_nonneg.mpr hh.2)]
  have hk : b ≤ k := by
    dsimp [b,k]
    nlinarith only [mul_nonneg hp.1 (sub_nonneg.mpr (cap l hl)),
      mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr (cap r hr))]
  rcases le_total l r with hlr | hrl
  · have hb : b ≤ h*r := by
      dsimp [b]
      nlinarith only [mul_nonneg (mul_nonneg hh.1 hp.1) (sub_nonneg.mpr hlr)]
    exact fan_three_faces_flux hs hb le_rfl hk
  · have hb : b ≤ h*l := by
      dsimp [b]
      nlinarith only [mul_nonneg (mul_nonneg hh.1 (sub_nonneg.mpr hp.2))
        (sub_nonneg.mpr hrl)]
    have hs' : y+x+z+w = 0 := by linarith only [hs]
    have aux := fan_three_faces_flux (f₀ := h*r) hs' hb le_rfl hk
    simpa only [add_comm y x, add_comm (abs y) (abs x),
      add_comm (h*r*abs y) (h*l*abs x), add_comm (h*r*y) (h*l*x)] using aux
```
