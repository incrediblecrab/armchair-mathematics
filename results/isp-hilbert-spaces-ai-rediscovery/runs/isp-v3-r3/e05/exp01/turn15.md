```lean
theorem arcPair_multiplier_one (n : ℤ) (a : ℝ) :
    (2 : ℂ)⁻¹ * (fourier (-n) (a : AddCircle (1 : ℝ)) +
      fourier (-n) (-(a : AddCircle (1 : ℝ)))) =
      (Real.cos (2 * Real.pi * (n : ℝ) * a) : ℂ) := by
  change (2 : ℂ)⁻¹ * (fourier (-n) (a : AddCircle (1 : ℝ)) +
    fourier (-n) ((-a : ℝ) : AddCircle (1 : ℝ))) = _
  rw [fourier_coe_apply, fourier_coe_apply, Complex.ofReal_cos]
  push_cast
  unfold Complex.cos
  ring_nf

theorem dyadic_arcPair_attenuates (k : ℕ) (n : ℤ)
    (hl : 2 ^ k ≤ n.natAbs) (hu : n.natAbs < 2 ^ (k + 1)) :
    let a : ℝ := 1 / (6 * (2 : ℝ) ^ k)
    ‖(2 : ℂ)⁻¹ * (fourier (-n) (a : AddCircle (1 : ℝ)) +
      fourier (-n) (-(a : AddCircle (1 : ℝ))))‖ ≤ 1 / 2 := by
  let a : ℝ := 1 / (6 * (2 : ℝ) ^ k)
  let θ := 2 * Real.pi * (n : ℝ) * a
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  have hn : (n.natAbs : ℝ) = |(n : ℝ)| := by cases n <;> simp
  have he : |θ| = (Real.pi / 3) * (n.natAbs : ℝ) / (2 : ℝ) ^ k := by
    change |(2 * Real.pi * (n : ℝ)) * a| = _
    rw [abs_mul, abs_of_nonneg ha, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), ← hn]
    dsimp [a]
    ring
  have h₁ : Real.pi / 3 ≤ |θ| := by
    rw [he, le_div_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by positivity)
  have h₂ : |θ| ≤ Real.pi - Real.pi / 3 := by
    have hu' : n.natAbs ≤ 2 ^ k * 2 := by simpa only [pow_succ] using hu.le
    have hcast : (n.natAbs : ℝ) ≤ (2 : ℝ) ^ k * 2 := by exact_mod_cast hu'
    rw [he, div_le_iff₀ hp]
    calc
      Real.pi / 3 * (n.natAbs : ℝ) ≤ Real.pi / 3 * ((2 : ℝ) ^ k * 2) :=
        mul_le_mul_of_nonneg_left hcast (by positivity)
      _ = _ := by ring
  have hπ : Real.pi - Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hmax := Real.cos_le_cos_of_nonneg_of_le_pi
    (by positivity : 0 ≤ Real.pi / 3) (h₂.trans hπ) h₁
  have hmin := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hπ h₂
  rw [Real.cos_pi_sub, Real.cos_pi_div_three] at hmin
  rw [Real.cos_pi_div_three] at hmax
  change ‖(2 : ℂ)⁻¹ * (fourier (-n) (a : AddCircle (1 : ℝ)) +
    fourier (-n) (-(a : AddCircle (1 : ℝ))))‖ ≤ _
  rw [arcPair_multiplier_one, Complex.norm_real, Real.norm_eq_abs]
  change |Real.cos θ| ≤ 1 / 2
  rw [← Real.cos_abs θ]
  exact abs_le.mpr ⟨hmin, hmax⟩
```
