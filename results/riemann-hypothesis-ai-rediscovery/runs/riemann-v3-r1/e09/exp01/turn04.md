```lean
open scoped BigOperators

noncomputable def dyadicSamplePhase (v : ℝ) : ℂ :=
  Complex.exp (((-(2 * (Real.pi * v)) : ℝ) : ℂ) * Complex.I)

theorem dyadic_sample_phase_norm (v : ℝ) : ‖dyadicSamplePhase v‖ = 1 := by
  simp [dyadicSamplePhase, Complex.norm_exp, Complex.mul_re]

theorem dyadic_sample_phase_period (j : ℕ) (v : ℝ) :
    dyadicSamplePhase ((j : ℝ) + v) = dyadicSamplePhase v := by
  have hp : dyadicSamplePhase (j : ℝ) = 1 := by
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨-(j : ℤ), ?_⟩
    push_cast
    ring
  have ha : dyadicSamplePhase ((j : ℝ) + v) =
      dyadicSamplePhase (j : ℝ) * dyadicSamplePhase v := by
    unfold dyadicSamplePhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [ha, hp, one_mul]

theorem dyadic_sample_geom_bound (q : ℂ) (hq : ‖q‖ = 1) (K : ℕ) :
    ‖1 - q‖ * ‖∑ k ∈ Finset.range K, q ^ k‖ ≤ 2 := by
  calc
    _ = ‖(∑ k ∈ Finset.range K, q ^ k) * (q - 1)‖ := by
      rw [norm_mul, norm_sub_rev (1 : ℂ) q, mul_comm]
    _ = ‖q ^ K - 1‖ := by rw [geom_sum_mul]
    _ ≤ ‖q ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by simp [norm_pow, hq] <;> norm_num

theorem dyadic_sample_chord_sq (t : ℝ) :
    ‖1 - Complex.exp (((-(2 * t) : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      (2 * Real.sin t) ^ 2 := by
  calc
    _ = (1 - Real.cos (2*t))^2 + (Real.sin (2*t))^2 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im] <;> ring
    _ = 2 - 2 * Real.cos (2*t) := by
      nlinarith only [Real.sin_sq_add_cos_sq (2*t)]
    _ = _ := by
      rw [Real.cos_two_mul]
      nlinarith only [Real.sin_sq_add_cos_sq t]

theorem dyadic_sample_chord_lower (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    4 * min u (1-u) ≤ ‖1 - dyadicSamplePhase u‖ := by
  have low (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1/2) :
      2*v ≤ Real.sin (Real.pi*v) := by
    have h₀ : 0 ≤ Real.pi*v := mul_nonneg Real.pi_pos.le hv
    have h₁ : Real.pi*v ≤ Real.pi/2 := by
      linarith only [mul_le_mul_of_nonneg_left hv' Real.pi_pos.le]
    have h : 2 / Real.pi * (Real.pi*v) ≤ Real.sin (Real.pi*v) := by
      first | exact Real.mul_le_sin h₀ h₁ | exact?
    rwa [show 2 / Real.pi * (Real.pi*v) = 2*v by field_simp [Real.pi_ne_zero]] at h
  have hs : 4 * min u (1-u) ≤ 2 * Real.sin (Real.pi*u) := by
    rcases le_total u (1-u) with hl | hr
    · rw [min_eq_left hl]
      linarith only [low u hu (by linarith only [hl])]
    · rw [min_eq_right hr]
      have h := low (1-u) (by linarith only [hu']) (by linarith only [hr])
      rw [show Real.pi * (1-u) = Real.pi - Real.pi*u by ring, Real.sin_pi_sub] at h
      linarith only [h]
  apply hs.trans
  by_contra! h
  have hsq := mul_self_lt_mul_self (norm_nonneg _) h
  change ‖1 - Complex.exp (((-(2 * (Real.pi*u)) : ℝ) : ℂ) * Complex.I)‖ *
    ‖1 - Complex.exp (((-(2 * (Real.pi*u)) : ℝ) : ℂ) * Complex.I)‖ < _ at hsq
  nlinarith only [hsq, dyadic_sample_chord_sq (Real.pi*u)]

theorem dyadic_sample_log_separation {A x : ℝ}
    (hA : 0 < A) (hx : A ≤ x) (hx' : x ≤ 2*A) :
    min (x-A) (2*A-x) / (2*A) ≤
      min (Real.log x - Real.log A) (Real.log (2*A) - Real.log x) := by
  have hx₀ := hA.trans_le hx
  have h₂ : 0 < 2*A := by positivity
  have hl := Real.log_le_sub_one_of_pos (div_pos hA hx₀)
  have hr := Real.log_le_sub_one_of_pos (div_pos hx₀ h₂)
  rw [Real.log_div hA.ne' hx₀.ne'] at hl
  rw [Real.log_div hx₀.ne' h₂.ne'] at hr
  apply le_min
  · calc
      _ ≤ (x-A)/(2*A) := div_le_div_of_nonneg_right (min_le_left _ _) h₂.le
      _ ≤ (x-A)/x := div_le_div_of_nonneg_left (sub_nonneg.mpr hx) hx₀ hx'
      _ ≤ _ := by rw [sub_div, div_self hx₀.ne']; linarith only [hl]
  · calc
      _ ≤ (2*A-x)/(2*A) := div_le_div_of_nonneg_right (min_le_right _ _) h₂.le
      _ ≤ _ := by rw [sub_div, div_self h₂.ne']; linarith only [hr]

theorem dyadic_sample_endpoint_bound (j K : ℕ) {x : ℝ}
    (hl : (2 : ℝ)^j ≤ x) (hr : x ≤ 2 * (2 : ℝ)^j) :
    min (x - 2^j) (2 * 2^j - x) *
      ‖∑ k ∈ Finset.range K, dyadicSamplePhase (Real.log x / Real.log 2) ^ k‖ ≤
      (2 : ℝ)^j * Real.log 2 := by
  let A : ℝ := 2^j
  let L : ℝ := Real.log 2
  let D := min (x-A) (2*A-x)
  let u := (Real.log x - Real.log A) / L
  let q := dyadicSamplePhase (Real.log x / L)
  change D * ‖∑ k ∈ Finset.range K, q^k‖ ≤ A*L
  have hA : 0 < A := by dsimp [A]; positivity
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hx : 0 < x := hA.trans_le hl
  have hlog : Real.log (2*A) = L + Real.log A := Real.log_mul (by norm_num) hA.ne'
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (Real.log_le_log hA hl)) hL.le
  have hright : 1 - u = (Real.log (2*A) - Real.log x) / L := by
    rw [hlog]
    dsimp only [u]
    field_simp [hL.ne'] <;> ring
  have hu' : u ≤ 1 := by
    have h := div_nonneg (sub_nonneg.mpr (Real.log_le_log hx hr)) hL.le
    rw [← hright] at h
    linarith only [h]
  have hsep := dyadic_sample_log_separation hA hl hr
  have hscaled : D / (2*A) / L ≤ min u (1-u) := by
    apply le_min
    · exact div_le_div_of_nonneg_right (hsep.trans (min_le_left _ _)) hL.le
    · rw [hright]
      exact div_le_div_of_nonneg_right (hsep.trans (min_le_right _ _)) hL.le
  have hpow : Real.log A = (j : ℝ) * L := by simp [A, L, Real.log_pow]
  have heq : q = dyadicSamplePhase u := by
    have hv : Real.log x / L = (j : ℝ) + u := by
      dsimp only [u]
      rw [hpow]
      field_simp [hL.ne'] <;> ring
    exact (congrArg dyadicSamplePhase hv).trans (dyadic_sample_phase_period j u)
  have hch : 4 * (D / (2*A) / L) ≤ ‖1-q‖ := by
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hscaled (by norm_num)).trans
      (dyadic_sample_chord_lower u hu hu')
  have hcross : 2*D ≤ A*L*‖1-q‖ := calc
    _ = A*L * (4 * (D / (2*A) / L)) := by field_simp [hA.ne', hL.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hch (mul_nonneg hA.le hL.le)
  have hg := dyadic_sample_geom_bound q (dyadic_sample_phase_norm _) K
  nlinarith only [mul_le_mul_of_nonneg_right hcross (norm_nonneg (∑ k ∈ Finset.range K, q^k)),
    mul_le_mul_of_nonneg_left hg (mul_nonneg hA.le hL.le)]

theorem dyadic_sample_harmonic (n : ℕ) :
    ∑ d ∈ Finset.range (n+1), 1 / ((d : ℝ)+1) ≤ 1 + Real.log ((n : ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h₁ : 0 < (n : ℝ)+1 := by positivity
    have h₂ : 0 < (n : ℝ)+1+1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos h₁ h₂)
    rw [Real.log_div h₁.ne' h₂.ne',
      show ((n : ℝ)+1)/((n : ℝ)+1+1)-1 = -(1/((n : ℝ)+1+1)) by
        field_simp [h₂.ne'] <;> ring] at h
    linarith only [ih, h]
```
