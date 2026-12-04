```lean
-- This gives a way to clear finitely many poles of the reciprocal of liXiPull
-- without assuming its Taylor coefficients, or those of liXiPull, are positive.
-- Repetitions in `roots` allow poles of higher order.
theorem nonnegative_polynomial_clears_poles
    (roots : List ℂ)
    (hroots : ∀ z ∈ roots, ¬ ∃ x : ℝ, 0 ≤ x ∧ z = (x : ℂ)) :
    ∃ q : Polynomial ℝ, 0 < q.coeff 0 ∧ (∀ k, 0 ≤ q.coeff k) ∧
      (roots.map (fun z => Polynomial.X - Polynomial.C z)).prod ∣
        q.map (algebraMap ℝ ℂ) := by
  classical
  have single (z : ℂ) (hz : ¬ ∃ x : ℝ, 0 ≤ x ∧ z = (x : ℂ)) :
      ∃ q : Polynomial ℝ, 0 < q.coeff 0 ∧ (∀ k, 0 ≤ q.coeff k) ∧
        Polynomial.X - Polynomial.C z ∣ q.map (algebraMap ℝ ℂ) := by
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hz ⟨0, le_rfl, by simp⟩
    have hr : ‖z‖ ≠ 0 := (norm_pos_iff.mpr hz0).ne'
    have hrc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hr
    let u : ℂ := z / (‖z‖ : ℂ)
    have hu : ‖u‖ = 1 := by
      simp [u, norm_div, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z), hr]
    have hscale : z = (‖z‖ : ℂ) * u := by
      dsimp only [u]
      field_simp [hrc] <;> ring
    have hle (k : ℕ) : (u ^ k).re ≤ 1 := by
      simpa only [norm_pow, hu, one_pow] using Complex.re_le_norm (u ^ k)
    have hsq (k : ℕ) :
        (u ^ k).re * (u ^ k).re + (u ^ k).im * (u ^ k).im = 1 := by
      simpa only [Complex.normSq_apply, norm_pow, hu, one_pow] using
        (Complex.sq_norm (u ^ k)).symm
    have hlt : u.re < 1 := by
      apply lt_of_le_of_ne (by simpa using hle 1)
      intro he
      have hh := hsq 1
      simp only [pow_one, he] at hh
      have hm : u.im * u.im = 0 := by linarith only [hh]
      have hi := (mul_eq_zero.mp hm).elim id id
      have heq : u = 1 := Complex.ext (by simpa using he) (by simpa using hi)
      exact hz ⟨‖z‖, norm_nonneg _, by simpa [heq] using hscale⟩
    have hpower : ∃ n : ℕ, (u ^ n).re ≤ 0 := by
      by_contra! h
      -- While the real part stays positive, squaring at least doubles
      -- its deficit from 1. That deficit cannot grow without bound.
      have step (j : ℕ) :
          2 * (1 - (u ^ j).re) ≤ 1 - (u ^ (j + j)).re := by
        rw [pow_add, Complex.mul_re]
        nlinarith only [hsq j, mul_nonneg (h j).le (sub_nonneg.mpr (hle j))]
      have iter (k : ℕ) : ∃ j : ℕ,
          (2 : ℝ) ^ k * (1 - u.re) ≤ 1 - (u ^ j).re := by
        induction k with
        | zero => exact ⟨1, by simp⟩
        | succ k ih =>
          obtain ⟨j, hj⟩ := ih
          refine ⟨j + j, ?_⟩
          rw [pow_succ]
          linarith only [hj, step j]
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (1 - u.re))
        (show (1 : ℝ) < 2 by norm_num)
      obtain ⟨j, hj⟩ := iter k
      linarith only [(div_lt_iff₀ (sub_pos.mpr hlt)).mp hk, hj, h j]
    obtain ⟨n, hn⟩ := hpower
    have hn0 : n ≠ 0 := by rintro rfl; norm_num at hn
    have hn2 : n + n ≠ 0 := by omega
    let t := z ^ n
    have ht0 : t ≠ 0 := pow_ne_zero n hz0
    have ht : t.re ≤ 0 := by
      have he : z ^ n = ((‖z‖ ^ n : ℝ) : ℂ) * u ^ n := calc
        z ^ n = ((‖z‖ : ℂ) * u) ^ n := congrArg (fun a : ℂ => a ^ n) hscale
        _ = _ := by rw [mul_pow, Complex.ofReal_pow]
      change (z ^ n).re ≤ 0
      rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (norm_nonneg z) n) hn
    let q : Polynomial ℝ := Polynomial.C (Complex.normSq t) +
      Polynomial.monomial n (-2 * t.re) + Polynomial.monomial (n + n) 1
    have hc : q.coeff 0 = Complex.normSq t := by
      simp [q, Polynomial.coeff_monomial, hn0, hn2, Ne.symm hn0, Ne.symm hn2]
    have hroot : Polynomial.IsRoot (q.map (algebraMap ℝ ℂ)) z := by
      have he : (↑(Complex.normSq t) : ℂ) + (↑(-2 * t.re) : ℂ) * t + t * t = 0 := by
        apply Complex.ext <;>
          simp [Complex.normSq_apply, Complex.add_re, Complex.add_im,
            Complex.mul_re, Complex.mul_im] <;> ring
      change Polynomial.eval z (q.map (algebraMap ℝ ℂ)) = 0
      simpa [q, Polynomial.eval_map, t, pow_add, mul_comm] using he
    refine ⟨q, ?_, ?_, Polynomial.dvd_iff_isRoot.mpr hroot⟩
    · rw [hc, ← Complex.sq_norm]
      exact pow_pos (norm_pos_iff.mpr ht0) _
    · intro k
      simp only [q, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_monomial]
      split_ifs <;> linarith only [Complex.normSq_nonneg t, ht]
  induction roots with
  | nil =>
    refine ⟨1, by simp, ?_, by simp⟩
    intro k
    by_cases hk : k = 0 <;> simp [Polynomial.coeff_one, hk, eq_comm]
  | cons z zs ih =>
    obtain ⟨q, hq0, hq, hqz⟩ := single z (hroots z (by simp))
    obtain ⟨p, hp0, hp, hpz⟩ := ih (fun w hw => hroots w (List.mem_cons_of_mem _ hw))
    refine ⟨q * p, ?_, ?_, ?_⟩
    · simpa using mul_pos hq0 hp0
    · intro k
      rw [Polynomial.coeff_mul]
      exact Finset.sum_nonneg (fun ij _ => mul_nonneg (hq ij.1) (hp ij.2))
    · simpa using mul_dvd_mul hqz hpz
```
