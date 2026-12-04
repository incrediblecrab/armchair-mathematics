```lean
private theorem strain_inverse_sq_comparison {Y D : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, HasDerivAt Y (D t) t ∧
      0 ≤ Y t ∧ D t ≤ C * (1 + Y t) ^ 3) :
    ((1 + Y a) ^ 2)⁻¹ ≤ ((1 + Y b) ^ 2)⁻¹ + 2 * C * (b - a) := by
  let H (t : ℝ) := ((1 + Y t) ^ 2)⁻¹ + 2 * C * t
  have hH (t : ℝ) (ht : t ∈ Icc a b) : ∃ d : ℝ, HasDerivAt H d t ∧ 0 ≤ d := by
    obtain ⟨hd, hY, hD⟩ := h t ht
    have hp : 0 < 1 + Y t := by linarith
    have h₁ : HasDerivAt (fun r => 1 + Y r) (D t) t := by
      simpa using hd.const_add (1 : ℝ)
    have hi : HasDerivAt (fun r => ((1 + Y r) ^ 2)⁻¹)
        (-(2 * (1 + Y t) * D t) / ((1 + Y t) ^ 2) ^ 2) t := by
      convert (h₁.pow 2).inv (pow_ne_zero 2 hp.ne') using 1 <;> simp <;> ring
    have hl : HasDerivAt (fun r : ℝ => 2 * C * r) (2 * C) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * C)
    refine ⟨_, hi.add hl, ?_⟩
    have hf : -(2 * C) ≤ -(2 * (1 + Y t) * D t) / ((1 + Y t) ^ 2) ^ 2 := by
      apply (le_div_iff₀ (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_left hD (show 0 ≤ 2 * (1 + Y t) by positivity)]
    linarith
  have hm : MonotoneOn H (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (by apply convex_Icc) ?_ ?_ ?_
    · intro t ht
      obtain ⟨d, hd, _⟩ := hH t ht
      exact hd.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨d, hd, _⟩ := hH t (interior_subset ht)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d, hd, hpos⟩ := hH t (interior_subset ht)
      rwa [hd.deriv]
  have hh := hm (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
    (show b ∈ Icc a b from ⟨hab, le_rfl⟩) hab
  dsimp [H] at hh
  linarith

private theorem strain_inverse_sq_at_breakdown {Y D : ℝ → ℝ} {s T C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ t ∈ Ico s T, HasDerivAt Y (D t) t ∧
      0 ≤ Y t ∧ D t ≤ C * (1 + Y t) ^ 3)
    (hbreak : ∀ t ∈ Ico s T, ∀ M : ℝ, ∃ r ∈ Ico t T, M ≤ Y r) :
    ∀ t ∈ Ico s T, ((1 + Y t) ^ 2)⁻¹ ≤ 2 * C * (T - t) := by
  intro t ht
  by_contra! hbad
  let δ := ((1 + Y t) ^ 2)⁻¹ - 2 * C * (T - t)
  have hδ : 0 < δ := sub_pos.mpr hbad
  obtain ⟨r, hr, hlarge⟩ := hbreak t ht δ⁻¹
  have hYr := (h r ⟨ht.1.trans hr.1, hr.2⟩).2.1
  have hprod : 1 ≤ δ * Y r := by
    simpa [hδ.ne'] using mul_le_mul_of_nonneg_left hlarge hδ.le
  have hsmall : ((1 + Y r) ^ 2)⁻¹ < δ := by
    rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
    nlinarith only [hprod, hδ, mul_nonneg hδ.le (sq_nonneg (Y r))]
  have hc := strain_inverse_sq_comparison (Y := Y) (D := D) (C := C) hr.1
    (fun z hz => h z ⟨ht.1.trans hz.1, hz.2.trans_lt hr.2⟩)
  have htime := mul_le_mul_of_nonneg_left
    (show r - t ≤ T - t from sub_le_sub_right hr.2.le t) (show 0 ≤ 2 * C by positivity)
  dsimp [δ] at hsmall
  linarith
```
