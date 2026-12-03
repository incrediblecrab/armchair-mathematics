```lean
namespace CircleCascade

theorem crossing_pressure_impulse {r u F : ℝ → ℝ} {a b G : ℝ}
    (hab : a ≤ b) (hG : G ≠ 0)
    (hr : ∀ t ∈ uIcc a b, 0 < r t)
    (hu : ∀ t ∈ uIcc a b, HasDerivAt r (u t) t)
    (ha : ∀ t ∈ uIcc a b, HasDerivAt u (G ^ 2 / r t ^ 3 - F t) t)
    (hF : ContinuousOn F (uIcc a b)) :
    |G| / r b ≤ Real.sqrt (u a ^ 2 + (G / r a) ^ 2) + ∫ t in a..b, |F t| := by
  let W := fun t => Real.sqrt (u t ^ 2 + (G / r t) ^ 2)
  have hpos (t : ℝ) (ht : t ∈ uIcc a b) : 0 < u t ^ 2 + (G / r t) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (div_ne_zero hG (hr t ht).ne'))
  have hWpos (t : ℝ) (ht : t ∈ uIcc a b) : 0 < W t := Real.sqrt_pos.2 (hpos t ht)
  have hQ (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun s => u s ^ 2 + (G / r s) ^ 2) (-(2 * u t * F t)) t := by
    convert ((ha t ht).pow 2).add
      (((hasDerivAt_const t G).div (hu t ht) (hr t ht).ne').pow 2) using 1
    all_goals first | rfl | (field_simp [(hr t ht).ne'] <;> ring)
  have hW (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt W (-u t * F t / W t) t := by
    have hn : Real.sqrt (u t ^ 2 + (G / r t) ^ 2) ≠ 0 := (hWpos t ht).ne'
    convert (Real.hasDerivAt_sqrt (hpos t ht).ne').comp t (hQ t ht) using 1
    all_goals first | rfl | (simp only [W] <;> field_simp [hn] <;> ring)
  have hbnd (t : ℝ) : |u t| ≤ W t ∧ |G / r t| ≤ W t := by
    constructor
    · calc
        |u t| = Real.sqrt (u t ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ W t := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    · calc
        |G / r t| = Real.sqrt ((G / r t) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ W t := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hrate (t : ℝ) (ht : t ∈ uIcc a b) : -u t * F t / W t ≤ |F t| := by
    apply (div_le_iff₀ (hWpos t ht)).2
    calc
      -u t * F t ≤ |-u t * F t| := le_abs_self _
      _ = |u t| * |F t| := by rw [abs_mul, abs_neg]
      _ ≤ W t * |F t| := mul_le_mul_of_nonneg_right (hbnd t).1 (abs_nonneg _)
      _ = _ := mul_comm _ _
  have cu : ContinuousOn u (uIcc a b) := fun t ht => (ha t ht).continuousAt.continuousWithinAt
  have cw : ContinuousOn W (uIcc a b) := fun t ht => (hW t ht).continuousAt.continuousWithinAt
  have ck : ContinuousOn (fun t => -u t * F t / W t) (uIcc a b) :=
    (cu.neg.mul hF).div cw (fun t ht => (hWpos t ht).ne')
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hW ck.intervalIntegrable
  have hm : 0 ≤ ∫ t in a..b, |F t| - (-u t * F t / W t) :=
    intervalIntegral.integral_nonneg hab (fun t ht =>
      sub_nonneg.mpr (hrate t (by rwa [uIcc_of_le hab])))
  rw [intervalIntegral.integral_sub hF.abs.intervalIntegrable ck.intervalIntegrable, hi] at hm
  have hb := (hbnd b).2
  rw [abs_div, abs_of_pos (hr b right_mem_uIcc)] at hb
  change |G| / r b ≤ W a + _
  linarith only [hm, hb]

end CircleCascade
```
