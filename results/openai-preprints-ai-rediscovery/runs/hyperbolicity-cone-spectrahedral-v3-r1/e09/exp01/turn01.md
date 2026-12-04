```lean
private theorem fibre_quadratic_coeff {q₀ q₁ q₂ r s K : ℝ}
    (h : ∀ u v : ℝ, (q₀*u^2 + q₁*(u*v) + q₂*v^2)^2 ≤
      K * ((r*u+v)*(s*u+v))^2) :
    q₀ = q₂*r*s := by
  have root (z : ℝ) (hz : z = r ∨ z = s) :
      q₀ - q₁*z + q₂*z^2 = 0 := by
    have hh : (q₀ - q₁*z + q₂*z^2)^2 ≤ 0 := calc
      _ = (q₀*1^2 + q₁*(1*(-z)) + q₂*(-z)^2)^2 := by ring
      _ ≤ _ := h 1 (-z)
      _ = 0 := by rcases hz with he | he <;> subst z <;> ring
    simpa using le_antisymm hh (sq_nonneg _)
  have hr := root r (Or.inl rfl)
  by_cases he : r = s
  · subst s
    have bounded (t : ℝ) : (q₂ + (q₁-2*q₂*r)*t)^2 ≤ K := calc
      _ = (q₀*t^2 + q₁*(t*(1-r*t)) + q₂*(1-r*t)^2)^2 := by
        apply congrArg (fun z : ℝ => z^2)
        linear_combination -(t^2) * hr
      _ ≤ _ := h t (1-r*t)
      _ = K := by ring
    have hd : q₁-2*q₂*r = 0 := by
      by_contra hn
      have ht := bounded ((K+1-q₂)/(q₁-2*q₂*r))
      have hc : (q₁-2*q₂*r)*((K+1-q₂)/(q₁-2*q₂*r)) = K+1-q₂ := by
        field_simp [hn]
      rw [hc] at ht
      nlinarith only [ht, sq_nonneg (2*K+1)]
    linear_combination hr + r * hd
  · have hs := root s (Or.inr rfl)
    have hp : (r-s)*(q₁-q₂*(r+s)) = 0 := by linear_combination hs - hr
    have hd := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr he)
    linear_combination hr + r * hd

theorem fibre_mixed_form_factor {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (f g : E →ₗ[ℝ] ℝ) (K : ℝ)
    (h : ∀ a, (B a a)^2 ≤ K * (f a * g a)^2)
    (b : E) (hf : f b ≠ 0) (hg : g b ≠ 0) (a : E) :
    B a a = (B b b / (f b * g b)) * (f a * g a) := by
  let r := f a / f b
  let s := g a / g b
  have hr : r * f b = f a := div_mul_cancel₀ _ hf
  have hs : s * g b = g a := div_mul_cancel₀ _ hg
  have hscaled (u v : ℝ) :
      (B a a*u^2 + (B a b + B b a)*(u*v) + B b b*v^2)^2 ≤
        (K*(f b*g b)^2) * ((r*u+v)*(s*u+v))^2 := calc
    _ = (B (u • a + v • b) (u • a + v • b))^2 := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    _ ≤ _ := h _
    _ = _ := by
      simp only [map_add, map_smul, smul_eq_mul]
      rw [← hr, ← hs]
      ring
  calc
    B a a = B b b*r*s := fibre_quadratic_coeff hscaled
    _ = _ := by dsimp [r, s]; field_simp [hf, hg] <;> ring
```
