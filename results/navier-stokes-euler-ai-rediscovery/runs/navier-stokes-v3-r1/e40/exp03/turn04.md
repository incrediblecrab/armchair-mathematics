```lean
open Set MeasureTheory

-- For vertical amplitude L = 3n, the signed quartic coefficient divided by
-- ‖z‖₂² is at least n, even as the occupied radial width β - n tends to zero.
theorem band_two_mode_sign {n β : ℝ} (hn : 1 ≤ n) (hb : 0 ≤ β)
    (hs : β ^ 2 = n ^ 2 + 1) :
    n ≤ (β - n) * ((3*n)^2 - (4*n^2 + 1) - n*β) := by
  have hh : (β - n) * (β + n) = 1 := by nlinarith only [hs]
  have hp : 0 ≤ β + n := by linarith
  have hm : 0 ≤ β - n := by
    by_contra! h
    linarith only [hh, mul_nonpos_of_nonpos_of_nonneg h.le hp]
  have h : n * (β + n) ≤ (3*n)^2 - (4*n^2 + 1) - n*β := by
    nlinarith only [hs, sq_nonneg (β - n), sq_nonneg (n - 1), hn]
  calc
    n = n * ((β - n) * (β + n)) := by rw [hh, mul_one]
    _ = (β - n) * (n * (β + n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hm

-- A is the product of the linear heat amplitudes at p and q.
-- H is the discarded-mode heat convolution. This gives its exact temporal
-- pairing with A, with no division by a difference of diffusion rates.
theorem band_heat_pair_mass {b α δ : ℝ} {A H : ℝ → ℝ}
    (hA : ∀ t ∈ uIcc 0 b, HasDerivAt A (-α * A t) t)
    (hH : ∀ t ∈ uIcc 0 b, HasDerivAt H (A t - δ * H t) t)
    (ha : A 0 = 1) (hh : H 0 = 0)
    (hi : IntervalIntegrable (fun t => A t * H t) volume 0 b) :
    2 * α * (α + δ) * (∫ t in (0:ℝ)..b, A t * H t) =
      1 - A b ^ 2 - 2 * α * (A b * H b) := by
  let c := -(2 * α * (α + δ))
  have hg (t : ℝ) (ht : t ∈ uIcc 0 b) :
      HasDerivAt (fun s => A s ^ 2 + (2*α) * (A s * H s))
        (c * (A t * H t)) t := by
    have d := ((hA t ht).pow 2).add
      ((hasDerivAt_const t (2*α)).mul ((hA t ht).mul (hH t ht)))
    convert d using 1 <;> first | rfl | (simp [c] <;> ring)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hg (hi.const_mul c)
  rw [intervalIntegral.integral_const_mul] at he
  simp only [ha, hh, one_pow, mul_zero, add_zero] at he
  dsimp [c] at he
  linarith only [he]
```
