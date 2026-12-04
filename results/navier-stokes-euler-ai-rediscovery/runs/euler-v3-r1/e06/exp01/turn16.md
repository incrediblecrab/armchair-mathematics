```lean
namespace VortexTube.CompactCore

-- Cut off the rotation before cutting off the irrotational strain. In spherical
-- coordinates the two curl components of χ(r)c(-y,x,0) are
-- 2cχ cos θ and -c(2χ+rχ') sin θ. A log-radius cutoff can keep -1 ≤ rχ' ≤ 0.
theorem rotation_cutoff_peak {χ d u v c : ℝ}
    (hχ : 0 ≤ χ) (hχ' : χ ≤ 1) (hd : -1 ≤ d) (hd' : d ≤ 0)
    (huv : u ^ 2 + v ^ 2 = 1) :
    (2 * c * χ * u) ^ 2 + (c * (2 * χ + d) * v) ^ 2 ≤ (2 * c) ^ 2 := by
  have ha : (2 * χ) ^ 2 ≤ 4 := by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ 2 - 2 * χ)
      (by linarith : 0 ≤ 2 + 2 * χ)]
  have hb : (2 * χ + d) ^ 2 ≤ 4 := by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ 2 - (2 * χ + d))
      (by linarith : 0 ≤ 2 + (2 * χ + d))]
  have h₁ := mul_le_mul_of_nonneg_right ha (sq_nonneg (c * u))
  have h₂ := mul_le_mul_of_nonneg_right hb (sq_nonneg (c * v))
  linear_combination h₁ + h₂ + 4 * c ^ 2 * huv

theorem affine_speed_sq (x y z c e : ℝ) :
    ((-x / 2 - c * y) / e) ^ 2 + ((c * x - y / 2) / e) ^ 2 + (z / e) ^ 2 =
      ((1 / 4 + c ^ 2) * (x ^ 2 + y ^ 2) + z ^ 2) / e ^ 2 := by
  simp only [div_pow]
  ring

-- The final selected cylinder has radius √e and height √e. Its initial
-- axial separation (at remaining time 1) is Z=e√e. On the entire leg
-- its radius is √ε, and its height is at most √ε: it stays in the affine core.
theorem cylinder_stays_in_core {e ε : ℝ} (he : 0 < e) (h : e ≤ ε) :
    e * Real.sqrt e / ε ≤ Real.sqrt ε := by
  apply (div_le_iff₀ (he.trans_le h)).2
  calc
    e * Real.sqrt e ≤ ε * Real.sqrt ε :=
      mul_le_mul h (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _) (he.trans_le h).le
    _ = _ := mul_comm _ _

-- The horizontal squared speed averaged over the disk of radius √ε
-- is (1/4+c²)/(2ε); the mean of z²/ε² on [0,Z/ε] is Z²/(3ε⁴).
-- Divide the resulting energy by π (the initial disk area).
noncomputable def tubeEnergy (c Z ε : ℝ) : ℝ :=
  Z * ((1 / 4 + c ^ 2) / (2 * ε) + Z ^ 2 / (3 * ε ^ 4))

theorem terminal_tube_energy (c : ℝ) {e : ℝ} (he : 0 < e) :
    tubeEnergy c (e * Real.sqrt e) e =
      Real.sqrt e * ((1 / 4 + c ^ 2) / 2 + 1 / 3) := by
  unfold tubeEnergy
  rw [mul_pow, Real.sq_sqrt he.le]
  field_simp [he.ne'] <;> ring

-- Φ is fixed throughout the entire sequence, but the terminal cap speed
-- difference is 1/√e. There is no curvature contribution.
theorem fixed_flux_cap_budget (Φ : ℝ) {e : ℝ} (hΦ : 0 < Φ) (he : 0 < e) :
    let Z := e * Real.sqrt e
    Z / e ^ 2 = 1 / Real.sqrt e ∧
    Φ * (Z / e - Z / (2 * e)) / (Φ * (Z / e ^ 2)) = e / 2 := by
  dsimp only
  constructor
  · have hs := Real.sq_sqrt he.le
    field_simp [he.ne', (Real.sqrt_pos.mpr he).ne'] <;>
      nlinarith only [hs, congrArg (fun x : ℝ => e * x) hs]
  · field_simp [hΦ.ne', he.ne', (Real.sqrt_pos.mpr he).ne'] <;> ring

end VortexTube.CompactCore
```
