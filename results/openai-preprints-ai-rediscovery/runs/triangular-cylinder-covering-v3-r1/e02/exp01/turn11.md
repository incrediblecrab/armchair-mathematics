```lean
theorem cut_small_cap_disk_and_chords {s t x y : ℝ}
    (hs : s ≤ 1/2) (ht : t ∈ Icc 0 s) :
    (|x| ≤ Real.sqrt 2 * t →
      (2*t - 3*s/2)^2 + x^2 ≤ (3*s/2)^2) ∧
    ((2*t - 3*s/2)^2 + x^2 + y^2 ≤ (3*s/2)^2 →
      |y| ≤ Real.sqrt 2 * (1-t)) := by
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  constructor
  · intro hx
    have hh := mul_self_le_mul_self (abs_nonneg x) hx
    rw [← sq, sq_abs, ← sq, mul_pow, hs2] at hh
    nlinarith only [hh, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  · intro hb
    have ht' := ht.2.trans hs
    have hn : 0 ≤ Real.sqrt 2 * (1-t) :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith only [ht'])
    have hg := mul_nonneg (show 0 ≤ 1-2*t by linarith only [ht'])
      (show 0 ≤ 2-3*t by linarith only [ht'])
    have hy : |y|^2 ≤ (Real.sqrt 2 * (1-t))^2 := by
      rw [sq_abs, mul_pow, hs2]
      nlinarith only [hg, hb, sq_nonneg x, mul_nonneg ht.1 (sub_nonneg.mpr hs)]
    nlinarith only [hy, hn, abs_nonneg y,
      sq_nonneg (|y| - Real.sqrt 2 * (1-t))]

theorem cut_ball_chord_load {a : ℝ} (ha : 0 < a) :
    (∫ y in -a..a, 1 / Real.sqrt (a^2-y^2)) = Real.pi := by
  let g := fun y : ℝ => Real.arcsin (y / a)
  have hc : Continuous g := Real.continuous_arcsin.comp (continuous_id.div_const a)
  have hd (y : ℝ) (hy : y ∈ Ioo (-a) a) :
      HasDerivAt g (1 / Real.sqrt (a^2-y^2)) y := by
    have h₁ : -1 < y / a := (lt_div_iff₀ ha).mpr (by linarith only [hy.1])
    have h₂ : y / a < 1 := (div_lt_iff₀ ha).mpr (by linarith only [hy.2])
    have he : a^2-y^2 = a^2*(1-(y/a)^2) := by field_simp <;> ring
    have hroot : Real.sqrt (a^2-y^2) = a * Real.sqrt (1-(y/a)^2) := by
      rw [he, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
    have h : HasDerivAt g ((1 / Real.sqrt (1-(y/a)^2)) * (1/a)) y :=
      (Real.hasDerivAt_arcsin h₁.ne' h₂.ne).comp y ((hasDerivAt_id y).div_const a)
    rwa [hroot, show 1 / (a * Real.sqrt (1-(y/a)^2)) =
        (1 / Real.sqrt (1-(y/a)^2)) * (1/a) by ring]
  have hab : -a ≤ a := by linarith
  have hi : IntervalIntegrable (fun y : ℝ => 1 / Real.sqrt (a^2-y^2)) volume (-a) a := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := g) hc.continuousOn
    · simpa only [min_eq_left hab, max_eq_right hab] using hd
    · intro y _; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc.continuousOn hd hi]
  simp [g, ha.ne', Real.arcsin_one] <;> ring

-- A face-parallel cut removes a homothetic tetrahedron. Its slice width
-- integral scales by q = (homothety ratio)^2 for EVERY slicing normal.
-- Thus the common-normal cut bound suffices even for independent normals.
theorem cut_homothetic_independent_normals {N : Type*} (whole cap rest : N → ℝ)
    {q target : ℝ} (hq : q ∈ Icc 0 1)
    (hcap : ∀ n, cap n = q * whole n)
    (hsplit : ∀ n, whole n ≤ cap n + rest n)
    (hwhole : ∀ n, target ≤ whole n) (n₁ n₂ : N) :
    target ≤ cap n₁ + rest n₂ := by
  have hr : (1-q)*whole n₂ ≤ rest n₂ := by
    have h := hsplit n₂
    rw [hcap] at h
    linarith only [h]
  rw [hcap]
  linarith only [hr, mul_le_mul_of_nonneg_left (hwhole n₁) hq.1,
    mul_le_mul_of_nonneg_left (hwhole n₂) (sub_nonneg.mpr hq.2)]
```
