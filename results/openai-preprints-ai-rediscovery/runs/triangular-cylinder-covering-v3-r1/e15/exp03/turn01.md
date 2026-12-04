```lean
noncomputable def needlePrice (w x : ℝ) : ℝ := 1 / Real.sqrt (1 + w^2*x)

theorem needle_tangent_identity (w x : ℝ) (hx : 0 ≤ x) :
    let t := Real.sqrt (1 + w^2*x)
    let h := Real.sqrt (1 + w^2/2)
    needlePrice w x = needlePrice w (1/2) - w^2*(x-1/2)/(2*h^3)
      + (t-h)^2*(t+2*h)/(2*h^3*t) := by
  intro t h
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have hh : 0 < h := Real.sqrt_pos.2 (by positivity)
  have ht2 : t^2 = 1 + w^2*x := Real.sq_sqrt (by positivity)
  have hh2 : h^2 = 1 + w^2/2 := Real.sq_sqrt (by positivity)
  have he : w^2*(x-1/2) = t^2-h^2 := by rw [ht2, hh2]; ring
  unfold needlePrice
  rw [show w^2*(1/2) = w^2/2 by ring]
  change 1/t = 1/h - w^2*(x-1/2)/(2*h^3) + _
  rw [he]
  field_simp [ht.ne', hh.ne'] <;> ring

theorem needle_tangent (w x : ℝ) (hx : 0 ≤ x) :
    needlePrice w (1/2) - (w^2/(2*(Real.sqrt (1+w^2/2))^3))*(x-1/2)
      ≤ needlePrice w x := by
  rw [needle_tangent_identity w x hx]
  dsimp only
  have h : 0 ≤ (Real.sqrt (1+w^2*x)-Real.sqrt (1+w^2/2))^2 *
      (Real.sqrt (1+w^2*x)+2*Real.sqrt (1+w^2/2)) /
      (2*(Real.sqrt (1+w^2/2))^3*Real.sqrt (1+w^2*x)) := by positivity
  linarith only [h]

theorem needle_symmetric_moment_bound (s M e E J₁ J₂ L R : ℝ)
    (hs : 0 < s) (hR : R = Real.sqrt (1/8) + s*M)
    (hleft : R^2*(1-4*s^2) - (1/24-2*s^4/3) ≤ R^2 - J₁ + R^2*e)
    (hright : R^2*(1-4*s^2) - (1/24-2*s^4/3) ≤ R^2 - J₂ + R^2*e)
    (h₁ : J₁ = 1/24+s*L+s^2*E) (h₂ : J₂ = 1/24-s*L+s^2*E) :
    E ≤ 4*(Real.sqrt (1/8)+s*M)^2-2*s^2/3+R^2*e/s^2 := by
  rw [← hR, le_add_div_iff₀ (sq_pos_of_pos hs)]
  nlinarith only [hleft, hright, h₁, h₂]
```
