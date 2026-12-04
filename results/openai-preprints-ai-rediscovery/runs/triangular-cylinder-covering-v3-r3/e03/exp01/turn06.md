```lean
-- In barycentric coordinates the direction has components xᵢ summing to
-- zero. fᵢ is the fraction of tetrahedron face i retained by a cell.
-- Flux balance bounds the absolute flux of the new faces from below by
-- |Σ fᵢ xᵢ|. Only three of the four face fractions need to exceed r.
lemma fan_three_faces_flux {r f₀ f₁ f₂ f₃ x₀ x₁ x₂ x₃ : ℝ}
    (hs : x₀ + x₁ + x₂ + x₃ = 0)
    (h₁ : r ≤ f₁) (h₂ : r ≤ f₂) (h₃ : r ≤ f₃) :
    r * (|x₀| + |x₁| + |x₂| + |x₃|) ≤
      f₀*|x₀| + f₁*|x₁| + f₂*|x₂| + f₃*|x₃| +
        |f₀*x₀ + f₁*x₁ + f₂*x₂ + f₃*x₃| := by
  let z := f₀*x₀ + f₁*x₁ + f₂*x₂ + f₃*x₃
  have he : (r-f₀)*x₀ =
      -z + (f₁-r)*x₁ + (f₂-r)*x₂ + (f₃-r)*x₃ := by
    dsimp [z]
    linear_combination r * hs
  have h : (r-f₀)*|x₀| ≤
      |z| + (f₁-r)*|x₁| + (f₂-r)*|x₂| + (f₃-r)*|x₃| := by
    calc
      _ ≤ |r-f₀|*|x₀| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
      _ = |(r-f₀)*x₀| := (abs_mul _ _).symm
      _ = _ := congrArg abs he
      _ ≤ | -z + (f₁-r)*x₁ + (f₂-r)*x₂| + |(f₃-r)*x₃| := abs_add_le _ _
      _ ≤ (| -z + (f₁-r)*x₁| + |(f₂-r)*x₂|) + |(f₃-r)*x₃| := by
        gcongr
        exact abs_add_le _ _
      _ ≤ ((|-z| + |(f₁-r)*x₁|) + |(f₂-r)*x₂|) + |(f₃-r)*x₃| := by
        gcongr
        exact abs_add_le _ _
      _ = _ := by
        simp only [abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr h₁),
          abs_of_nonneg (sub_nonneg.mpr h₂), abs_of_nonneg (sub_nonneg.mpr h₃)]
  change _ ≤ _ + |z|
  linarith only [h]

-- Exact scalar price for an asymmetric fan: in the triangular shadow
-- split at the image of the fourth vertex, the two halves have weights
-- p and 1-p, common apex height h, and independent bottom intercepts l,r.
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
```
