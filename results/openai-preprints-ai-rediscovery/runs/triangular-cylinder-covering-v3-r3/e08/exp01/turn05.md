```lean
open scoped BigOperators

-- A cover with total quotient area 1 is saturated in the middle square.
-- To exclude it for EVERY affine metric it suffices to bound its second
-- velocity moment; this does not require each velocity to be an edge.
lemma mesh_price_of_second_moment {m : ℕ} (a d : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 < d i)
    (hm : ∑ i, a i = 1) (hq : ∑ i, a i * (d i)^2 ≤ 1/4) :
    2 ≤ ∑ i, a i / d i := by
  have ht (i : Fin m) : 3 - 4*(d i)^2 ≤ 1 / d i := by
    apply (le_div_iff₀ (hd i)).2
    nlinarith only [mul_nonneg (show 0 ≤ d i + 1 by linarith [hd i])
      (sq_nonneg (2*d i-1))]
  calc
    (2 : ℝ) ≤ 3 * (∑ i, a i) - 4 * (∑ i, a i * (d i)^2) := by
      rw [hm]
      linarith
    _ = ∑ i, a i * (3 - 4*(d i)^2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ _ := Finset.sum_le_sum (fun i _ => by
      simpa only [one_div, div_eq_mul_inv] using mul_le_mul_of_nonneg_left (ht i) (ha i))

-- In the reference tetrahedron the slice at x=t is the centered
-- (1+t)-by-(1-t) rectangle. For X,S,W the metric columns, the integral
-- of ‖tX+sS+wW‖² on this rectangle has this exact even part.
lemma mesh_rectangle_moment (t xx ss ww : ℝ) :
    (1+t)*(1-t)*(t^2*xx + ((1+t)^2*ss + (1-t)^2*ww)/12) +
    (1-t)*(1+t)*(t^2*xx + ((1-t)^2*ss + (1+t)^2*ww)/12) =
    2*((ss+ww)/12 + t^2*xx - t^4*(xx+(ss+ww)/12)) := by ring

-- Lifting the four cross-edge diameter constraints gives the requisite
-- joint bound on the transverse radius of the middle square.
lemma mesh_cross_pair (X Y : Space)
    (hp : ‖(2:ℝ) • X + Y‖ ≤ 1) (hn : ‖(2:ℝ) • X - Y‖ ≤ 1) :
    4*‖X‖^2 + ‖Y‖^2 ≤ 1 := by
  have h₁ : ‖(2:ℝ) • X + Y‖^2 ≤ 1 := by
    nlinarith only [hp, norm_nonneg ((2:ℝ) • X + Y),
      mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 1 + ‖(2:ℝ) • X + Y‖ by positivity)]
  have h₂ : ‖(2:ℝ) • X - Y‖^2 ≤ 1 := by
    nlinarith only [hn, norm_nonneg ((2:ℝ) • X - Y),
      mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 1 + ‖(2:ℝ) • X - Y‖ by positivity)]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at h₁ h₂ ⊢
  linarith
```
