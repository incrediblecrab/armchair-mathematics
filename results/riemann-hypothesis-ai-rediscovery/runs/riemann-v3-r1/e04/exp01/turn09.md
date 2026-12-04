```lean
open MeasureTheory Set Filter
open scoped Topology

-- A zero gives a sharp positive error floor, without needing Jensen's formula.
theorem hardy_fit_zero_gap (c : ℕ → ℂ) {a : ℂ} (ha : ‖a‖ < 1)
    {E : ℝ} (hb : ∀ N, (∑ k ∈ Finset.range N, ‖c k‖ ^ 2) ≤ E)
    (hz : HasSum (fun k : ℕ => c k * a ^ (k + 1)) (-1)) :
    1 - ‖a‖ ^ 2 ≤ E * ‖a‖ ^ 2 := by
  let u := ‖a‖ ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hu1 : u < 1 := by
    dsimp [u]
    nlinarith only [mul_pos (sub_pos.mpr ha) (show 0 < 1 + ‖a‖ by positivity)]
  have he : 0 ≤ E := by simpa using hb 0
  have hk (k : ℕ) : (‖a‖ ^ (k + 1)) ^ 2 = u * u ^ k := by
    calc
      _ = (‖a‖ ^ 2) ^ (k + 1) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = _ := by dsimp [u]; rw [pow_succ, mul_comm]
  have hN (N : ℕ) :
      ‖∑ k ∈ Finset.range N, c k * a ^ (k + 1)‖ ^ 2 ≤
        E * ∑ k ∈ Finset.range N, u * u ^ k := by
    have hh := norm_sum_le (Finset.range N) (fun k => c k * a ^ (k + 1))
    simp only [norm_mul, norm_pow] at hh
    calc
      _ ≤ (∑ k ∈ Finset.range N, ‖c k‖ * ‖a‖ ^ (k + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hh 2
      _ ≤ _ := (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun k => ‖c k‖)
        (fun k => ‖a‖ ^ (k + 1))).trans (by
          simp_rw [hk]
          exact mul_le_mul_of_nonneg_right (hb N)
            (Finset.sum_nonneg (fun _ _ => mul_nonneg hu (pow_nonneg hu _))))
  have hg := ((hasSum_geometric_of_lt_one hu hu1).mul_left u).tendsto_sum_nat
  have h := le_of_tendsto_of_tendsto' (hz.tendsto_sum_nat.norm.pow 2)
    (tendsto_const_nhds.mul hg) hN
  have h' : (1 : ℝ) ≤ (E * u) / (1 - u) := by
    simpa [div_eq_mul_inv, mul_assoc] using h
  simpa only [one_mul] using (le_div_iff₀ (sub_pos.mpr hu1)).mp h'

theorem P_of_hardy_polynomial_fits (Q : ℕ → Polynomial ℂ) (c : ℕ → ℕ → ℂ)
    (E : ℕ → ℝ)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ n, E n < ε)
    (henergy : ∀ n N, (∑ k ∈ Finset.range N, ‖c n k‖ ^ 2) ≤ E n)
    (hseries : ∀ n (s : ℂ), 1 / 2 < s.re → s.re < 1 →
      HasSum (fun k : ℕ => c n k * (1 - s⁻¹) ^ (k + 1))
        ((Q n).eval (1 - s⁻¹) * ((1 - s⁻¹) * riemannZeta s) - 1)) : P := by
  apply P_iff_right_half_strip.mpr
  intro s hl hu hz
  have hs : s ≠ 0 := by rintro rfl; norm_num at hl
  let a := 1 - s⁻¹
  have ha : ‖a‖ < 1 := by
    rw [show a = (s - 1) / s by dsimp [a]; field_simp [hs], norm_div,
      div_lt_one (norm_pos_iff.mpr hs)]
    by_contra! hle
    have hsq := pow_le_pow_left₀ (norm_nonneg s) hle 2
    rw [Complex.sq_norm, Complex.sq_norm] at hsq
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero] at hsq
    nlinarith
  have hpos : 0 < 1 - ‖a‖ ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr ha) (show 0 < 1 + ‖a‖ by positivity)]
  obtain ⟨n, hn⟩ := hsmall _ hpos
  have hc : HasSum (fun k : ℕ => c n k * a ^ (k + 1)) (-1) := by
    simpa only [hz, mul_zero, zero_sub, a] using hseries n s hl hu
  have hE : 0 ≤ E n := by simpa using henergy n 0
  have h := hardy_fit_zero_gap (c n) ha (henergy n) hc
  exact (not_lt_of_ge (h.trans (mul_le_of_le_one_right hE (by linarith only [hpos])))) hn

open scoped FourierTransform
#check Real.fourier_eq
#check Real.fourier_real_eq
#check FourierTransform.fourier
#check MeasureTheory.MemLp.toLp
#check MeasureTheory.Lp.norm_fourier
#check MeasureTheory.Lp.fourier_toLp
#check MeasureTheory.Lp.fourier_eq
#check Real.fourierIntegral_congr_ae
#check Real.integral_comp_exp
#check integral_comp_exp
#check Real.volume_preimage_exp
```
