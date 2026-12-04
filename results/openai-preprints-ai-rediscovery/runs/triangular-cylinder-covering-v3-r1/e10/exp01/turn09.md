```lean
-- A cone with slice radius ((1-k)*(1-t)+k*t)/2 may move its
-- center with velocity (x,y) whenever |x| ≤ k, |y| ≤ 1-k.
-- On the boundary diamond take k=|x|. Choose correlation -g.
theorem sweptCone_diamond_floor (g x y : ℝ) (hd : |x| + |y| = 1) :
    (1 - |g|)/2 ≤ x^2 + 2*g*x*y + y^2 - (1-g^2)*(|x| - 1/2)^2 := by
  have hy : |y| = 1 - |x| := by linarith
  have hxy := neg_abs_le (g*x*y)
  rw [abs_mul, abs_mul, hy] at hxy
  have hyy := sq_abs y
  rw [hy] at hyy
  have hpos : 0 ≤ (1 + 2*|g| + g^2) * (|x| - 1/2)^2 := by positivity
  nlinarith only [hxy,hyy,sq_abs x,hpos]

private theorem sweptCone_ray_cross (a b u v : ℝ) (h : |a| + |b| ≤ 1)
    (huv : u ≠ 0 ∨ v ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ |a+t*u| + |b+t*v| = 1 := by
  have cross (z w : ℝ) (hw : w ≠ 0) :
      ∃ s : ℝ, 0 ≤ s ∧ 1 ≤ |z+s*w| := by
    let s := (1+|z|)/|w|
    have hp : 0 < |w| := abs_pos.mpr hw
    have hs : 0 ≤ s := div_nonneg (by positivity) hp.le
    have he : |s*w| = 1+|z| := by
      rw [abs_mul, abs_of_nonneg hs]
      exact div_mul_cancel₀ _ hp.ne'
    have hh := abs_add_le (z+s*w) (-z)
    have hsub : z+s*w + -z = s*w := by ring
    rw [hsub,abs_neg,he] at hh
    exact ⟨s,hs,by linarith⟩
  let f := fun t : ℝ => |a+t*u| + |b+t*v|
  obtain ⟨s,hs,hfs⟩ : ∃ s : ℝ, 0 ≤ s ∧ 1 ≤ f s := by
    rcases huv with hu | hv
    · obtain ⟨s,hs,H⟩ := cross a u hu
      exact ⟨s,hs,H.trans (le_add_of_nonneg_right (abs_nonneg _))⟩
    · obtain ⟨s,hs,H⟩ := cross b v hv
      exact ⟨s,hs,H.trans (le_add_of_nonneg_left (abs_nonneg _))⟩
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hf0 : f 0 ≤ 1 := by simpa [f] using h
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hs hf.continuousOn ⟨hf0,hfs⟩
  exact ⟨t,ht.1,he⟩

-- All centered slope vectors in ONE closed halfplane through the
-- origin, not merely two oblique axes, get the same certificate.
theorem sweptCone_halfplane (g l r c a b u v : ℝ)
    (hab : |a| + |b| ≤ 1) (hl : a+g*b = -l) (hr : b+g*a = -r)
    (hc : c ≤ (1 - |g|)/2) (huv : u ≠ 0 ∨ v ≠ 0) :
    ∃ x y : ℝ, |x| + |y| = 1 ∧ ∀ p q : ℝ,
      (p+g*q)*u + (q+g*p)*v ≤ 0 →
      c + p^2 + q^2 + 2*g*p*q + 2*l*p + 2*r*q ≤
        (p-x)^2 + 2*g*(p-x)*(q-y) + (q-y)^2 - (1-g^2)*(|x| - 1/2)^2 := by
  obtain ⟨t,ht,he⟩ := sweptCone_ray_cross a b u v hab huv
  refine ⟨a+t*u,b+t*v,he,?_⟩
  intro p q hpq
  have H := sweptCone_diamond_floor g _ _ he
  have H' := mul_nonpos_of_nonneg_of_nonpos ht hpq
  have hl' : l = -(a+g*b) := by linarith
  have hr' : r = -(b+g*a) := by linarith
  rw [hl',hr']
  nlinarith only [H,H',hc]
```
