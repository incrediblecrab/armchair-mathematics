```lean
open Set Filter
open scoped Topology

private theorem width_slope_bound {ν ε m e d i q : ℝ}
    (hε : 0 < ε) (hm : 0 < m) (hmν : m * (4 * ν) ≤ 1)
    (he : 0 ≤ e) (hd : 0 ≤ d) (hprod : m ≤ e * d)
    (hunc : 9 * e^2 ≤ 4 * i * d) (hw : i ≤ (9 * ν - ε) * e)
    (hq : q ≤ ε * m / 9) :
    e / 2 - 2 * ν * d + q * Real.sqrt e ≤ -(ε * m / 9) := by
  have he' : 0 < e := by
    by_contra! h
    rw [le_antisymm h he, zero_mul] at hprod
    linarith
  have hcancel : 9 * e ≤ 4 * ((9 * ν - ε) * d) := by
    apply (mul_le_mul_iff_right₀ he').mp
    nlinarith only [hunc, mul_le_mul_of_nonneg_right hw hd]
  have hgap : e / 2 ≤ 2 * ν * d - (2 * ε / 9) * d := by
    nlinarith only [hcancel]
  have hed : e ≤ (4 * ν) * d := by
    nlinarith only [hgap, mul_nonneg hε.le hd]
  have hme : m * e ≤ d := calc
    m * e ≤ m * ((4 * ν) * d) := mul_le_mul_of_nonneg_left hed hm.le
    _ = (m * (4 * ν)) * d := (mul_assoc _ _ _).symm
    _ ≤ 1 * d := mul_le_mul_of_nonneg_right hmν hd
    _ = d := one_mul _
  have hmd : m ≤ d := by
    by_cases h : e ≤ 1
    · simpa only [one_mul] using hprod.trans (mul_le_mul_of_nonneg_right h hd)
    · simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge h)) hm.le).trans hme
  have ham : 2 * Real.sqrt e ≤ 1 + e := by
    nlinarith only [sq_nonneg (Real.sqrt e - 1), Real.sq_sqrt he]
  have hms : m * Real.sqrt e ≤ d := by
    nlinarith only [mul_le_mul_of_nonneg_left ham hm.le, hme, hmd]
  have herr : q * Real.sqrt e ≤ (ε / 9) * d := calc
    q * Real.sqrt e ≤ (ε * m / 9) * Real.sqrt e :=
      mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)
    _ = (ε / 9) * (m * Real.sqrt e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hms (by positivity)
  nlinarith only [hgap, herr,
    mul_le_mul_of_nonneg_left hmd (show 0 ≤ ε / 9 by positivity)]

private theorem width_negative_tail_impossible {E : ℝ → ℝ} {R δ : ℝ} (hδ : 0 < δ)
    (hn : ∀ t ≥ R, 0 ≤ E t)
    (hd : ∀ t ≥ R, DifferentiableAt ℝ E t)
    (hs : ∀ t ≥ R, deriv E t ≤ -δ) : False := by
  let F : ℝ → ℝ := fun t => E t + δ * t
  have hF (t : ℝ) (ht : R ≤ t) : HasDerivAt F (deriv E t + δ) t := by
    have h := (hd t ht).hasDerivAt.add ((hasDerivAt_id t).const_mul δ)
    change HasDerivAt (fun z : ℝ => E z + δ * z) (deriv E t + δ * 1) t at h
    simpa only [mul_one] using h
  have ha : AntitoneOn F (Ici R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t ht => (hF t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hF t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hF t (le_of_lt ht)).deriv]
      linarith only [hs t (le_of_lt ht)]
  let t := R + (E R + 1) / δ
  have ht : R ≤ t := by
    dsimp [t]
    have := hn R le_rfl
    linarith [div_nonneg (show 0 ≤ E R + 1 by linarith) hδ.le]
  have h := ha (mem_Ici.mpr (le_refl R)) (mem_Ici.mpr ht) ht
  change E t + δ*t ≤ E R + δ*R at h
  have heq : δ*t = δ*R + E R + 1 := by
    dsimp [t]
    field_simp [hδ.ne'] <;> ring
  linarith only [h, heq, hn t ht]

theorem narrow_width_exclusion {ν ε c : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hc : 0 < c) {E D I q : ℝ → ℝ} (hq : Tendsto q atTop (𝓝 0))
    (hbranch : ∀ᶠ t in atTop,
      0 ≤ E t ∧ 0 ≤ D t ∧ c ≤ E t * D t ∧
      9 * (E t)^2 ≤ 4 * I t * D t ∧ DifferentiableAt ℝ E t ∧
      deriv E t ≤ E t / 2 - 2 * ν * D t + q t * Real.sqrt (E t)) :
    ¬ ∀ᶠ t in atTop, I t ≤ (9 * ν - ε) * E t := by
  intro hw
  let m := min c (4 * ν)⁻¹
  have hm : 0 < m := lt_min hc (inv_pos.mpr (by positivity))
  have hmν : m * (4 * ν) ≤ 1 := calc
    _ ≤ (4 * ν)⁻¹ * (4 * ν) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)
  have hδ : 0 < ε * m / 9 := by positivity
  have hsmall := (tendsto_order.mp hq).2 (ε * m / 9) hδ
  have htail : ∀ᶠ t in atTop,
      0 ≤ E t ∧ DifferentiableAt ℝ E t ∧ deriv E t ≤ -(ε * m / 9) := by
    filter_upwards [hbranch, hw, hsmall] with t hb hwt hqt
    obtain ⟨he, hd, hp, hu, hdiff, hs⟩ := hb
    exact ⟨he, hdiff, hs.trans (width_slope_bound hε hm hmν he hd
      ((min_le_left _ _).trans hp) hu hwt hqt.le)⟩
  obtain ⟨R, hR⟩ := eventually_atTop.1 htail
  exact width_negative_tail_impossible hδ
    (fun t ht => (hR t ht).1) (fun t ht => (hR t ht).2.1)
    (fun t ht => (hR t ht).2.2)
```
