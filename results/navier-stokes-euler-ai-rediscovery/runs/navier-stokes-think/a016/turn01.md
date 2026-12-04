```lean
open scoped InnerProductSpace RealInnerProductSpace

/-- A bound for critical nonlinear transfer using both inviscid cancellations.
For the Navier–Stokes application, `N` tests convection, and `wp`, `wm` are
the positive and negative helicity parts of `|∇|u` (with the sign removed).
The right-hand side couples each sector's radial variance to the dissipation
in the *opposite* sector. No division by a possibly singular Gram matrix is needed. -/
theorem helical_critical_transfer_gram_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : H →L[ℝ] ℝ) (u wp wm : H)
    (horth : ⟪wp, wm⟫_ℝ = 0)
    (henergy : N u = 0) (hhelicity : N (wp - wm) = 0) :
    let A := ‖u‖ ^ 2
    let Dp := ‖wp‖ ^ 2
    let Dm := ‖wm‖ ^ 2
    let Bp := ⟪u, wp⟫_ℝ
    let Bm := ⟪u, wm⟫_ℝ
    (A * (Dp + Dm) - (Bp - Bm) ^ 2) * (N (wp + wm)) ^ 2 ≤
      4 * ‖N‖ ^ 2 * (A * Dp * Dm - Bp ^ 2 * Dm - Bm ^ 2 * Dp) := by
  have kernel_bound (q z : H) (hq : N q = 0) :
      ‖q‖ ^ 2 * (N z) ^ 2 ≤
        ‖N‖ ^ 2 * (‖q‖ ^ 2 * ‖z‖ ^ 2 - ⟪q, z⟫_ℝ ^ 2) := by
    by_cases hzero : q = 0
    · simp [hzero]
    have hpos : 0 < ‖q‖ ^ 2 := pow_pos (norm_pos_iff.mpr hzero) 2
    let r := ‖q‖ ^ 2 • z - ⟪q, z⟫_ℝ • q
    have hNr : N r = ‖q‖ ^ 2 * N z := by simp [r, hq, smul_eq_mul]
    have hcomm : ⟪z, q⟫_ℝ = ⟪q, z⟫_ℝ := real_inner_comm _ _
    have hr : ‖r‖ ^ 2 = ‖q‖ ^ 2 * (‖q‖ ^ 2 * ‖z‖ ^ 2 - ⟪q, z⟫_ℝ ^ 2) := by
      calc
        ‖r‖ ^ 2 = ⟪r, r⟫_ℝ := by rw [real_inner_self_eq_norm_sq]
        _ = _ := by
          simp only [r, inner_sub_left, inner_sub_right, real_inner_smul_left,
            real_inner_smul_right, real_inner_self_eq_norm_sq, hcomm] <;> ring
    have hb : (N r) ^ 2 ≤ ‖N‖ ^ 2 * ‖r‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using
        pow_le_pow_left₀ (norm_nonneg (N r)) (N.le_opNorm r) 2
    rw [hNr, hr] at hb
    have hb' : ‖q‖ ^ 2 * (‖q‖ ^ 2 * (N z) ^ 2) ≤
        ‖q‖ ^ 2 * (‖N‖ ^ 2 * (‖q‖ ^ 2 * ‖z‖ ^ 2 - ⟪q, z⟫_ℝ ^ 2)) := by
      convert hb using 1 <;> ring
    exact le_of_not_gt fun h => (not_lt_of_ge hb') (mul_lt_mul_of_pos_left h hpos)
  have hN : N wp = N wm := sub_eq_zero.mp (by simpa only [map_sub] using hhelicity)
  by_cases hzero : wp = 0
  · subst wp
    have hm : N wm = 0 := by simpa using hN.symm
    simp [hm]
  let A := ‖u‖ ^ 2
  let Dp := ‖wp‖ ^ 2
  let Dm := ‖wm‖ ^ 2
  let Bp := ⟪u, wp⟫_ℝ
  let Bm := ⟪u, wm⟫_ℝ
  let S := Dp + Dm
  let c := Bp - Bm
  let G := A * Dp * Dm - Bp ^ 2 * Dm - Bm ^ 2 * Dp
  have hS : 0 < S :=
    add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hzero) 2) (sq_nonneg _)
  have hrev : ⟪wm, wp⟫_ℝ = 0 := (real_inner_comm _ _).trans horth
  have hp : ⟪wp, u⟫_ℝ = ⟪u, wp⟫_ℝ := real_inner_comm _ _
  have hm : ⟪wm, u⟫_ℝ = ⟪u, wm⟫_ℝ := real_inner_comm _ _
  let q := S • u - c • (wp - wm)
  let z := Dm • wp + Dp • wm
  have hNq : N q = 0 := by simp [q, henergy, hN]
  have hNz : N z = S * N wm := by simp [z, S, hN, smul_eq_mul] <;> ring
  have hq : ‖q‖ ^ 2 = S * (A * S - c ^ 2) := by
    calc
      ‖q‖ ^ 2 = ⟪q, q⟫_ℝ := by rw [real_inner_self_eq_norm_sq]
      _ = _ := by
        simp only [q, S, A, c, Dp, Dm, Bp, Bm, inner_sub_left, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hp, hm, horth, hrev] <;> ring
  have hz : ‖z‖ ^ 2 = S * Dp * Dm := by
    calc
      ‖z‖ ^ 2 = ⟪z, z⟫_ℝ := by rw [real_inner_self_eq_norm_sq]
      _ = _ := by
        simp only [z, S, Dp, Dm, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, horth, hrev] <;> ring
  have hqz : ⟪q, z⟫_ℝ = S * (Dm * Bp + Dp * Bm) := by
    simp only [q, z, S, c, Bp, Bm, Dp, Dm, inner_add_right, inner_sub_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      horth, hrev] <;> ring
  have hb := kernel_bound q z hNq
  simp only [hq, hNz, hz, hqz] at hb
  have hb' : S ^ 3 * ((A * S - c ^ 2) * (N wm) ^ 2) ≤ S ^ 3 * (‖N‖ ^ 2 * G) := by
    convert hb using 1 <;> dsimp only [S, c, G] <;> ring
  have hcrit : (A * S - c ^ 2) * (N wm) ^ 2 ≤ ‖N‖ ^ 2 * G :=
    le_of_not_gt fun h => (not_lt_of_ge hb') (mul_lt_mul_of_pos_left h (pow_pos hS 3))
  change (A * S - c ^ 2) * (N (wp + wm)) ^ 2 ≤ 4 * ‖N‖ ^ 2 * G
  rw [map_add, hN]
  convert mul_le_mul_of_nonneg_left hcrit (by norm_num : (0 : ℝ) ≤ 4) using 1 <;> ring
```
