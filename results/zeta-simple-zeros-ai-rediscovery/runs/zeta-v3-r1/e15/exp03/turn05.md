```lean
namespace MellinWeights

open Filter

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
    _ = _ := by field_simp [hv.ne', hv'.ne']; ring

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
    (Eventually.of_forall (reciprocal_partial a y ha))⟩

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
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply, pow_two] <;> ring
    have hp : 0 < ‖z+(n : ℂ)‖ := by
      apply norm_pos_iff.mpr
      intro h
      have hh := congrArg Complex.re h
      simp at hh
      linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      _ = Real.exp (Real.log ‖z+(n : ℂ)‖) := by
        congr 1
        rw [← he, Real.log_pow]; ring
      _ = _ := Real.exp_log hp
  induction N with
  | zero => simp [logDen]
  | succ n ih =>
    simp only [logDen, Finset.sum_range_succ, Finset.prod_range_succ, Real.exp_add] at ih ⊢
    rw [ih, ht n]

private theorem seq_norm (z : ℂ) (hz : 1/8 ≤ z.re) {N : ℕ} (hN : 0 < N) :
    ‖Complex.GammaSeq z N‖ =
      (N : ℝ)^z.re * ‖(N.factorial : ℂ)‖ / Real.exp (logDen z.re (N+1) z.im) := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  have he : ‖(N : ℂ)^z‖ = (N : ℝ)^z.re := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos hp z
  rw [Complex.GammaSeq, norm_div, norm_mul, he, exp_logDen z hz, norm_prod]

theorem gamma_vertical {z w : ℂ} (h : z.re = w.re) (hz : 1/8 ≤ z.re) :
    ‖Complex.Gamma z‖ ≤ Real.exp (130 * |z.im-w.im|) * ‖Complex.Gamma w‖ := by
  apply le_of_tendsto_of_tendsto (Complex.GammaSeq_tendsto_Gamma z).norm
    ((Complex.GammaSeq_tendsto_Gamma w).norm.const_mul (Real.exp (130 * |z.im-w.im|)))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  change ‖Complex.GammaSeq z N‖ ≤ Real.exp (130 * |z.im-w.im|) * ‖Complex.GammaSeq w N‖
  rw [seq_norm z hz hN, seq_norm w (h ▸ hz) hN, ← h, ← mul_div_assoc,
    div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)]
  have he : Real.exp (logDen z.re (N+1) w.im) ≤
      Real.exp (130*|z.im-w.im|) * Real.exp (logDen z.re (N+1) z.im) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [(abs_le.mp (logDen_shift z.re hz (N+1) w.im z.im)).1]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left he
      (show 0 ≤ (N : ℝ)^z.re * ‖(N.factorial : ℂ)‖ by positivity)
    _ = _ := by ring

theorem gamma_integer_shift (w : ℂ) (hw : 0 < w.re) (k : ℕ)
    (R : ℝ) (hR : ‖w‖ + (k : ℝ) ≤ R) :
    ‖Complex.Gamma (w + (k : ℂ))‖ ≤ R^k * ‖Complex.Gamma w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : ‖w‖ + (k : ℝ) ≤ R := by rw [Nat.cast_succ] at hR; linarith
    have hn : w + (k : ℂ) ≠ 0 := by
      intro hh
      have hr := congrArg Complex.re hh
      simp at hr
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hnorm : ‖w + (k : ℂ)‖ ≤ R := (norm_add_le _ _).trans (by simpa using hk)
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hn, norm_mul]
    calc
      _ ≤ R * (R^k * ‖Complex.Gamma w‖) :=
        mul_le_mul hnorm (ih hk) (norm_nonneg _) ((by positivity : 0 ≤ ‖w‖ + (k : ℝ)).trans hk)
      _ = _ := by ring

theorem right_line_ratio {z w : ℂ} (h : w.re = z.re) (hz : 1/8 ≤ z.re) :
    ‖Complex.Gamma (w + (2000 : ℂ)) / Complex.Gamma z‖ ≤
      (‖w‖ + 2000)^2000 * Real.exp (130 * |w.im-z.im|) := by
  have hp : 0 < z.re := by linarith
  have hw : 0 < w.re := by rwa [h]
  have hi := gamma_integer_shift w hw 2000 (‖w‖+2000) (by norm_num)
  have hv := gamma_vertical h (h ▸ hz)
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hp))]
  calc
    _ ≤ (‖w‖+2000)^2000 * ‖Complex.Gamma w‖ := by simpa using hi
    _ ≤ _ := (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (mul_assoc _ _ _).symm

theorem right_line_envelope {z₁ z₂ w₁ w₂ : ℂ} {T v : ℝ} (hT : 1 ≤ T)
    (hr₁ : w₁.re = z₁.re) (hr₂ : w₂.re = z₂.re)
    (ha₁ : 1/8 ≤ z₁.re) (ha₂ : 1/8 ≤ z₂.re)
    (hs₁ : ‖w₁‖ ≤ 3*T + |v|) (hs₂ : ‖w₂‖ ≤ 3*T + |v|)
    (hv₁ : |w₁.im-z₁.im| ≤ |v|/2) (hv₂ : |w₂.im-z₂.im| ≤ |v|/2) :
    Real.exp (-v^2) * (‖Complex.Gamma (w₁+2000) / Complex.Gamma z₁‖ *
      ‖Complex.Gamma (w₂+2000) / Complex.Gamma z₂‖) ≤
    T^4000 * ((2003+|v|)^4000 * Real.exp (130*|v|-v^2)) := by
  let B := T*(2003+|v|)
  let E := Real.exp (65*|v|)
  have hT₀ : 0 ≤ T := by linarith
  have hB : 0 ≤ B := mul_nonneg hT₀ (by positivity)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have fac {z w : ℂ} (hr : w.re = z.re) (ha : 1/8 ≤ z.re)
      (hs : ‖w‖ ≤ 3*T+|v|) (hv : |w.im-z.im| ≤ |v|/2) :
      ‖Complex.Gamma (w+2000) / Complex.Gamma z‖ ≤ B^2000 * E := by
    have hb : ‖w‖+2000 ≤ B := by
      dsimp only [B]
      nlinarith only [hs, hT, mul_nonneg (sub_nonneg.mpr hT) (abs_nonneg v)]
    have he : Real.exp (130*|w.im-z.im|) ≤ E :=
      Real.exp_le_exp.mpr (by linarith only [hv])
    exact (right_line_ratio hr ha).trans
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hb _) he (Real.exp_pos _).le (pow_nonneg hB _))
  have he₁ : E*E = Real.exp (130*|v|) := by
    dsimp only [E]
    rw [← Real.exp_add]
    congr 1
    ring
  have he₂ : Real.exp (-v^2)*Real.exp (130*|v|) = Real.exp (130*|v|-v^2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ Real.exp (-v^2) * ((B^2000 * E) * (B^2000 * E)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (fac hr₁ ha₁ hs₁ hv₁) (fac hr₂ ha₂ hs₂ hv₂)
          (norm_nonneg _) (mul_nonneg (pow_nonneg hB _) hE)) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_mul_mul_comm (B^2000) E (B^2000) E, ← pow_add, he₁, ← he₂]
      change Real.exp (-v^2) * ((T*(2003+|v|))^4000 * Real.exp (130*|v|)) = _
      rw [mul_pow]
      ac_rfl

end MellinWeights
```
