```lean
open MeasureTheory Set
open scoped BigOperators

-- T j is the lifted angular bound (without the kernel comparison constant)
-- at length 2^j L.  Its square is bounded by the mixed mass estimate
-- using ||P_(2l)||₂² = P_(4l)(0) = 1/(64 π² l³).
theorem annular_dynamic_coarse_tail
    (Z L : ℝ) (hZ : 0 ≤ Z) (hL : 0 < L)
    (hcut : Z ≤ L^3 * (1+Z)^2) (T : ℕ → ℝ)
    (hT : ∀ j, 64 * Real.pi^2 * L^3 * (8:ℝ)^j * (T j)^2 ≤ Z^3) :
    ∀ N, (∑ j ∈ Finset.range N, T j) / (1+Z) ≤ Z / (4 * Real.pi) := by
  let D := Z * (1+Z) / (8 * Real.pi)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hs (j : ℕ) : T j ≤ D * (1/2 : ℝ)^j := by
    have hp : ((2:ℝ)^j)^2 ≤ (8:ℝ)^j := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hsq : (8 * Real.pi * (2:ℝ)^j * T j)^2 ≤ (Z*(1+Z))^2 := by
      apply (mul_le_mul_iff_left₀ (show 0 < L^3 by positivity)).mp
      calc
        _ = 64 * Real.pi^2 * L^3 * ((2:ℝ)^j)^2 * (T j)^2 := by ring
        _ ≤ 64 * Real.pi^2 * L^3 * (8:ℝ)^j * (T j)^2 := by gcongr
        _ ≤ Z^3 := hT j
        _ ≤ _ := by
          nlinarith only [mul_le_mul_of_nonneg_left hcut (sq_nonneg Z)]
    have hb : 8 * Real.pi * (2:ℝ)^j * T j ≤ Z*(1+Z) := calc
      _ ≤ Real.sqrt ((Z*(1+Z))^2) := Real.le_sqrt_of_sq_le hsq
      _ = _ := Real.sqrt_sq (by positivity)
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    change T j * (2:ℝ)^j ≤ Z*(1+Z) / (8 * Real.pi)
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hb]
  have hpartial (N : ℕ) :
      (∑ j ∈ Finset.range N, T j) + 2 * D * (1/2 : ℝ)^N ≤ 2*D := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith only [ih, hs N]
  intro N
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ 2*D := by linarith only [hpartial N,
      show 0 ≤ 2 * D * (1/2:ℝ)^N by positivity]
    _ = _ := by dsimp [D]; ring

#check MeasureTheory.integral_integral_swap
#check MeasureTheory.eLpNorm_mono_ae
#check Real.HolderConjugate
#check Real.HolderConjugate.two_two
#check Real.sqrt_eq_rpow
```
