```lean
-- A continuum certificate for a subfamily missed by the plane test:
-- both obliques have centered velocities (p,0), with arbitrary slopes p.
-- In the slice |x| ≤ (1-t)/2, |y| ≤ t/2, use the density
-- 1/(π sqrt(pairedFoldRad h t x y)) on the positive radicand.
-- The fold in y matters: an oblique line of constant y never crosses it.

def pairedFoldRadiusSq (h t : ℝ) : ℝ :=
  t*(1-t)/4 + h^2*(t-1/2)^2

def pairedFoldRad (h t x y : ℝ) : ℝ :=
  pairedFoldRadiusSq h t - (x-h*(t-1/2))^2 - (|y|-t/2)^2

-- Below the middle, each y has its entire arcsine interval in x.
-- Above the middle, each x has two half-arcsine intervals in y.
-- Thus the shorter-coordinate marginal has density one in each slice;
-- both coordinate marginals have density at most one.
theorem pairedFold_slice_factors (h t : ℝ) (hh : |h| ≤ 1/2)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      pairedFoldRadiusSq h t - (t/2)^2 = (1/2-t)*a ∧
      pairedFoldRadiusSq h t - ((1-t)/2+|h|*(t-1/2))^2 = (t-1/2)*b := by
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  have hh2 : h^2 ≤ 1/4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  refine ⟨t/2-h^2*(t-1/2), (1/2-|h|)*(1-t), ?_,
    mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr ht'), ?_, ?_⟩
  · have H : 0 ≤ 1/2-h^2 := by linarith
    nlinarith only [mul_nonneg ht H, sq_nonneg h]
  · unfold pairedFoldRadiusSq
    ring
  · unfold pairedFoldRadiusSq
    rw [← sq_abs h]
    ring

-- Along each oblique line the unrestricted arcsine integral is either
-- zero or π/sqrt(Q), independently of the two intercepts.
theorem pairedFold_line_quadratic (h p x y : ℝ) (hh : |h| ≤ 1/2) :
    let Q := p^2-2*p*h+1/2
    0 < Q ∧ ∃ M z : ℝ, ∀ t : ℝ,
      pairedFoldRad h t (x+p*t) y = M-Q*(t-z)^2 := by
  intro Q
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  have hQ : 0 < Q := by
    dsimp [Q]
    nlinarith only [sq_nonneg (p-h),
      mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  let b := 1/4-h^2-2*(x+h/2)*(p-h)+|y|
  let a := pairedFoldRad h 0 x y
  have he (t : ℝ) : pairedFoldRad h t (x+p*t) y = a+b*t-Q*t^2 := by
    dsimp [a,b,Q,pairedFoldRad,pairedFoldRadiusSq]
    ring
  refine ⟨hQ, a+b^2/(4*Q), b/(2*Q), fun t => ?_⟩
  rw [he]
  field_simp [hQ.ne'] <;> ring

-- The certificate also handles nonorthogonal opposite diameter edges
-- and a midpoint displacement c not perpendicular to their span.
-- Q dominates the squared physical speed; take h = -⟪c,u⟫.
theorem pairedFold_metric (c u v : Space) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hc : ∀ i ∈ ({-(1/2),1/2} : Set ℝ), ∀ j ∈ ({-(1/2),1/2} : Set ℝ),
      ‖c+i • u+j • v‖ ≤ 1) :
    let h := -(inner ℝ c u)
    |h| ≤ 1/2 ∧ ∀ p : ℝ, ‖c+p • u‖^2 ≤ p^2-2*p*h+1/2 := by
  intro h
  have half (x : Space) (hp : ‖x+(1/2 : ℝ) • v‖ ≤ 1)
      (hm : ‖x+(-(1/2) : ℝ) • v‖ ≤ 1) : ‖x‖^2 ≤ 3/4 := by
    have H := pow_le_pow_left₀ (norm_nonneg _) hp 2
    have J := pow_le_pow_left₀ (norm_nonneg _) hm 2
    simp only [norm_add_sq_real, real_inner_smul_right, norm_smul, hv] at H J
    norm_num [Real.norm_eq_abs] at H J
    linarith only [H,J]
  have H := half (c+(1/2 : ℝ) • u)
    (hc _ (by simp) _ (by simp)) (hc _ (by simp) _ (by simp))
  have J := half (c+(-(1/2) : ℝ) • u)
    (hc _ (by simp) _ (by simp)) (hc _ (by simp) _ (by simp))
  simp only [norm_add_sq_real, real_inner_smul_right, norm_smul, hu] at H J
  norm_num [Real.norm_eq_abs] at H J
  constructor
  · change |-(inner ℝ c u)| ≤ 1/2
    rw [abs_neg, abs_le]
    constructor <;> linarith only [H,J,sq_nonneg ‖c‖]
  · intro p
    dsimp only [h]
    simp only [norm_add_sq_real, real_inner_smul_right, norm_smul, hu,
      Real.norm_eq_abs, mul_one, sq_abs]
    linarith only [H,J]
```
