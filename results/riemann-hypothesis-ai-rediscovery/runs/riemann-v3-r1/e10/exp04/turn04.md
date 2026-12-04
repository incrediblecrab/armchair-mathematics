```lean
noncomputable def dnDualProd (b : ℝ) (z : ℂ) (N : ℕ) : ℂ :=
  ∏ k ∈ Finset.range N, (z - (k : ℂ)) / (z + (b : ℂ) + (k : ℂ))

noncomputable def dnDualMoment (b : ℝ) (z : ℂ) (m : ℕ) : ℂ :=
  dnDualProd b z m / (z + (b : ℂ) + (m : ℂ))

theorem dnDual_step {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < b + 2*z.re) (m : ℕ) :
    (b + 2*z.re) * ((b + 2*(m : ℝ)) * ‖dnDualMoment b z m‖^2) +
      ‖dnDualProd b z (m+1)‖^2 = ‖dnDualProd b z m‖^2 := by
  let d : ℂ := z + (b : ℂ) + (m : ℂ)
  have hdre : 0 < d.re := by
    simp only [d, Complex.add_re, Complex.ofReal_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd : 0 < ‖d‖ := hdre.trans_le (Complex.re_le_norm d)
  have hgap : ‖d‖^2 - ‖z - (m : ℂ)‖^2 = (b + 2*z.re)*(b + 2*(m : ℝ)) := by
    simp [d, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
      Complex.add_im, Complex.sub_im] <;> ring
  have hp : dnDualProd b z (m+1) = dnDualProd b z m * ((z - (m : ℂ)) / d) :=
    Finset.prod_range_succ _ _
  rw [hp]
  change (b + 2*z.re) * ((b + 2*(m : ℝ)) * ‖dnDualProd b z m / d‖^2) +
    ‖dnDualProd b z m * ((z - (m : ℂ)) / d)‖^2 = _
  simp only [norm_div, norm_mul, div_pow, mul_pow]
  calc
    _ = ‖dnDualProd b z m‖^2 *
        (((b + 2*z.re)*(b + 2*(m : ℝ)) + ‖z - (m : ℂ)‖^2) / ‖d‖^2) := by ring
    _ = _ := by rw [← hgap, sub_add_cancel, div_self (pow_ne_zero _ hd.ne'), mul_one]

theorem dnDual_resolution {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < b + 2*z.re) (N : ℕ) :
    (b + 2*z.re) * (∑ m ∈ Finset.range N, (b + 2*(m : ℝ)) * ‖dnDualMoment b z m‖^2) +
      ‖dnDualProd b z N‖^2 = 1 := by
  induction N with
  | zero => simp [dnDualProd]
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, add_assoc, dnDual_step hb hz N]
    exact ih

theorem dnDual_uniform_bound {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < b + 2*z.re)
    (N : ℕ) :
    (∑ m ∈ Finset.range N, (b + 2*(m : ℝ)) * ‖dnDualMoment b z m‖^2) ≤
      1 / (b + 2*z.re) := by
  apply (le_div_iff₀ hz).2
  linarith only [dnDual_resolution hb hz N, sq_nonneg ‖dnDualProd b z N‖]
```
