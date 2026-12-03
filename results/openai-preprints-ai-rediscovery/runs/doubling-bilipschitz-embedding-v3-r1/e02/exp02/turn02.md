```lean
theorem transverse_spread {r s D α u v : ℝ}
    (hs : s ≤ 1) (hD : 1 ≤ D) (hα : 0 ≤ α)
    (hr : r^2 ≤ s/(16*D)) (hdef : 1-α^2 ≤ s/(16*D))
    (hu₁ : (u-α)^2 ≤ 1+r^2) (hu₂ : (u+α)^2 ≤ 1+r^2)
    (hv₁ : (v-α)^2 ≤ 1+r^2) (hv₂ : (v+α)^2 ≤ 1+r^2) :
    |u-v| ≤ (r^2+1-α^2)/α ∧ (r^2+1-α^2)/α ≤ s/(4*D) := by
  have hsmall : s/(16*D) ≤ 1/16 := by
    apply (div_le_iff₀ (by positivity : 0 < 16*D)).2
    linarith
  have hhalf : 1/2 ≤ α := by
    by_contra! h
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1/2-α) (by linarith : 0 ≤ 1/2+α)]
  have ha : 0 < α := by linarith
  have htwo : 2*(s/(16*D)) = (1/2)*(s/(4*D)) := by ring
  have hnon : 0 ≤ s/(4*D) := by nlinarith only [htwo, hr, sq_nonneg r]
  constructor
  · apply (le_div_iff₀ ha).2
    rcases le_total v u with huv | huv
    · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
      nlinarith only [hu₂, hv₁, sq_nonneg u, sq_nonneg v]
    · rw [abs_of_nonpos (sub_nonpos.mpr huv)]
      nlinarith only [hu₁, hv₂, sq_nonneg u, sq_nonneg v]
  · apply (div_le_iff₀ ha).2
    linarith [mul_le_mul_of_nonneg_right hhalf hnon]

theorem transverse_proxy_projection {d D s ε m p q : ℝ}
    (hD : 1 ≤ D) (hs : s ≤ d)
    (he : 0 ≤ ε) (he' : ε ≤ s/(16*D))
    (hproxy : d - 2*ε ≤ D*m)
    (hext : m ≤ p + 2*ε)
    (hproj : p ≤ q + s/(4*D)) :
    d/(2*D) ≤ q := by
  have hpos : 0 < D := by linarith
  have hε := (le_div_iff₀ (by positivity : 0 < 16*D)).1 he'
  have heD : ε ≤ D*ε := by nlinarith [mul_nonneg (sub_nonneg.mpr hD) he]
  have h₁ := mul_le_mul_of_nonneg_left hext hpos.le
  have h₂ := mul_le_mul_of_nonneg_left hproj hpos.le
  have hcancel : D * (s/(4*D)) = s/4 := by field_simp <;> ring
  apply (div_le_iff₀ (by positivity : 0 < 2*D)).2
  nlinarith only [hproxy, hε, heD, h₁, h₂, hcancel, hs]

-- With exact marks one only needs to replace legs, not all cloud-cloud pairs.
-- Normalize the maximum leg stretch to one; a is the global lower scale.
theorem transverse_leg_gain {I : Type*} {r s D α a : ℝ}
    (u : I → ℝ) (d q : I → I → ℝ)
    (hs₀ : 0 ≤ s) (hs : s ≤ 1) (hD : 1 ≤ D) (ha : 1 ≤ D*a)
    (hα : 0 ≤ α) (hr : r^2 ≤ s/(16*D))
    (hleg₁ : ∀ i, (u i-α)^2 ≤ 1+r^2)
    (hleg₂ : ∀ i, (u i+α)^2 ≤ 1+r^2)
    (hdiag : ∀ i, d i i = 0) (hq : ∀ i j, 0 ≤ q i j)
    (hsep : ∀ i j, i ≠ j → s ≤ d i j)
    (hpair : ∀ i j, a*d i j ≤ |u i-u j| + q i j)
    (hbad : ¬ ∀ i j, (3*a/4)*d i j ≤ q i j) :
    s/(16*D) < 1-α^2 := by
  by_contra! hdef
  apply hbad
  intro i j
  by_cases hij : i = j
  · subst j
    simpa [hdiag] using hq i i
  have hdist := hsep i j hij
  have hspread := transverse_spread hs hD hα hr hdef
    (hleg₁ i) (hleg₂ i) (hleg₁ j) (hleg₂ j)
  have hbudget : s/(4*D) ≤ a*d i j/4 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*D)).2
    nlinarith only [hdist, mul_le_mul_of_nonneg_right ha (hs₀.trans hdist)]
  linarith only [hspread.1.trans hspread.2, hbudget, hpair i j]
```
