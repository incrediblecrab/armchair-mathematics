```lean
namespace MellinWeights

private theorem reciprocal_step (a y : ℝ) (ha : 1/8 ≤ a) (n : ℕ) :
    1 / (((n : ℝ) + a)^2 + y^2) + 130 / (1 + |y| + n + 1) ≤
      130 / (1 + |y| + n) := by
  let u := (n : ℝ) + a
  let v := 1 + |y| + (n : ℝ)
  let d := u^2 + y^2
  change 1/d + 130/(v+1) ≤ 130/v
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hu : 0 < u := by dsimp [u]; linarith
  have hv₁ : 1 ≤ v := by dsimp [v]; linarith [abs_nonneg y]
  have hv : 0 < v := by linarith
  have hv' : 0 < v+1 := by linarith
  have hd : 0 < d := add_pos_of_pos_of_nonneg (sq_pos_of_pos hu) (sq_nonneg y)
  have hlin : v ≤ 8*u + |y| := by dsimp [v,u]; linarith
  have hprod : v*(v+1) ≤ 130*d := by
    have h₁ := mul_le_mul_of_nonneg_left (show v+1 ≤ 2*v by linarith) hv.le
    have h₂ := mul_self_le_mul_self hv.le hlin
    dsimp [d]
    nlinarith only [h₁, h₂, sq_nonneg (u-8*|y|), sq_abs y]
  have hdiv : 1/d ≤ 130/(v*(v+1)) :=
    (div_le_div_iff₀ hd (mul_pos hv hv')).mpr (by simpa using hprod)
  calc
    _ ≤ 130/(v*(v+1)) + 130/(v+1) := add_le_add hdiv le_rfl
    _ = _ := by field_simp [hv.ne', hv'.ne'] <;> ring

theorem reciprocal_partial (a y : ℝ) (ha : 1/8 ≤ a) (N : ℕ) :
    (∑ n ∈ Finset.range N, 1 / (((n : ℝ)+a)^2+y^2)) ≤ 130/(1+|y|) := by
  let f := fun n : ℕ => 1 / (((n : ℝ)+a)^2+y^2)
  have ht (M : ℕ) :
      (∑ n ∈ Finset.range M, f n) + 130/(1+|y|+M) ≤ 130/(1+|y|) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc (1+|y|) (M : ℝ) 1]
      have hs := reciprocal_step a y ha M
      change f M + 130/(1+|y|+M+1) ≤ _ at hs
      linarith only [ih, hs]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ (130 : ℝ)/(1+|y|+N))).trans (ht N)

theorem reciprocal_series (a y : ℝ) (ha : 1/8 ≤ a) :
    Summable (fun n : ℕ => 1 / (((n : ℝ)+a)^2+y^2)) ∧
    (∑' n : ℕ, 1 / (((n : ℝ)+a)^2+y^2)) ≤ 130/(1+|y|) := by
  have hs := summable_of_sum_range_le
    (f := fun n : ℕ => 1 / (((n : ℝ)+a)^2+y^2))
    (fun n => by positivity) (reciprocal_partial a y ha)
  exact ⟨hs, le_of_tendsto hs.hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall (reciprocal_partial a y ha))⟩

noncomputable def logDen (a : ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, Real.log (((n : ℝ)+a)^2+y^2) / 2

theorem logDen_deriv (a : ℝ) (ha : 1/8 ≤ a) (N : ℕ) (y : ℝ) :
    HasDerivAt (logDen a N)
      (y * ∑ n ∈ Finset.range N, 1 / (((n : ℝ)+a)^2+y^2)) y := by
  induction N with
  | zero =>
    rw [show logDen a 0 = (fun _ : ℝ => (0 : ℝ)) by funext t; simp [logDen]]
    simpa using (hasDerivAt_const y (0 : ℝ))
  | succ n ih =>
    have hu : 0 < (n : ℝ)+a := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd : 0 < ((n : ℝ)+a)^2+y^2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hu) (sq_nonneg y)
    have h : HasDerivAt (fun t : ℝ => Real.log (((n : ℝ)+a)^2+t^2) / 2)
        (y * (1 / (((n : ℝ)+a)^2+y^2))) y := by
      convert ((((hasDerivAt_pow 2 y).const_add (((n : ℝ)+a)^2)).log hd.ne').div_const 2)
        using 1 <;> ring
    rw [show logDen a (n+1) = logDen a n + (fun t : ℝ => Real.log (((n : ℝ)+a)^2+t^2)/2)
      by funext t; simp [logDen, Finset.sum_range_succ]]
    simpa only [Finset.sum_range_succ, mul_add] using ih.add h

theorem logDen_shift (a : ℝ) (ha : 1/8 ≤ a) (N : ℕ) (x y : ℝ) :
    |logDen a N y - logDen a N x| ≤ 130 * |y-x| := by
  let D := fun t : ℝ => t * ∑ n ∈ Finset.range N, 1 / (((n : ℝ)+a)^2+t^2)
  have hD (t : ℝ) : |D t| ≤ 130 := by
    have hn : 0 ≤ ∑ n ∈ Finset.range N, 1 / (((n : ℝ)+a)^2+t^2) :=
      Finset.sum_nonneg fun _ _ => by positivity
    dsimp only [D]
    rw [abs_mul, abs_of_nonneg hn]
    calc
      _ ≤ |t| * (130 / (1+|t|)) :=
        mul_le_mul_of_nonneg_left (reciprocal_partial a t ha N) (abs_nonneg _)
      _ ≤ 130 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 1+|t|)]
        linarith
  have hc : Continuous (logDen a N) :=
    continuous_iff_continuousAt.mpr fun t => (logDen_deriv a ha N t).continuousAt
  have hord (u v : ℝ) (huv : u < v) :
      |logDen a N v - logDen a N u| ≤ 130 * |v-u| := by
    obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope (logDen a N) D huv
      hc.continuousOn (fun z _ => logDen_deriv a ha N z)
    have he := (eq_div_iff (sub_ne_zero.mpr huv.ne')).mp ht
    rw [← he, abs_mul]
    exact mul_le_mul_of_nonneg_right (hD _) (abs_nonneg _)
  rcases lt_trichotomy x y with h | rfl | h
  · exact hord _ _ h
  · simp
  · simpa only [abs_sub_comm (logDen a N x) (logDen a N y), abs_sub_comm x y]
      using hord _ _ h

theorem exp_logDen (z : ℂ) (hz : 1/8 ≤ z.re) (N : ℕ) :
    Real.exp (logDen z.re N z.im) = ∏ n ∈ Finset.range N, ‖z + (n : ℂ)‖ := by
  have ht (n : ℕ) : Real.exp (Real.log (((n : ℝ)+z.re)^2+z.im^2)/2) = ‖z + (n : ℂ)‖ := by
    have he : ‖z+(n : ℂ)‖^2 = ((n : ℝ)+z.re)^2+z.im^2 := by
      simp [Complex.sq_norm, Complex.normSq_apply, pow_two] <;> ring
    have hp : 0 < ‖z+(n : ℂ)‖ := by
      apply norm_pos_iff.mpr
      intro h
      have hh := congrArg Complex.re h
      simp at hh
      linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      _ = Real.exp (Real.log ‖z+(n : ℂ)‖) := by
        congr 1
        rw [← he, Real.log_pow] <;> ring
      _ = _ := Real.exp_log hp
  induction N with
  | zero => simp [logDen]
  | succ n ih =>
    simp only [logDen, Finset.sum_range_succ, Finset.prod_range_succ, Real.exp_add] at ih ⊢
    rw [ih, ht n]

theorem vertical_products {z w : ℂ} (h : z.re = w.re) (hz : 1/8 ≤ z.re) (N : ℕ) :
    (∏ n ∈ Finset.range N, ‖z + (n : ℂ)‖) ≤
      Real.exp (130 * |z.im-w.im|) * ∏ n ∈ Finset.range N, ‖w + (n : ℂ)‖ := by
  rw [← exp_logDen z hz, ← exp_logDen w (h ▸ hz), ← Real.exp_add, ← h]
  apply Real.exp_le_exp.mpr
  linarith only [(abs_le.mp (logDen_shift z.re hz N w.im z.im)).2]

example (z : ℂ) (N : ℕ) : Complex.GammaSeq z N = Complex.GammaSeq z N := by
  conv_lhs => unfold Complex.GammaSeq
  trace_state
  rfl

example (z w : ℂ) : Complex.betaIntegral z w = Complex.betaIntegral z w := by
  conv_lhs => unfold Complex.betaIntegral
  trace_state
  rfl

example : True := by
  try have h₁ := @Complex.Gamma_add_one
  try have h₂ := @Complex.Gamma_ne_zero
  try have h₃ := @Complex.Gamma_ne_zero_of_re_pos
  try have h₄ := @Complex.norm_cpow_eq_rpow_re_of_pos
  try have h₅ := @Complex.ofReal_Gamma
  try have h₆ := @Complex.betaIntegral_convergent
  try have h₇ := @Complex.GammaSeq_tendsto_Gamma
  trace_state
  trivial

end MellinWeights
```
