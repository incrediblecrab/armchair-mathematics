```lean
namespace MellinGammaBound

open Filter
open scoped Topology

noncomputable section

private def L (x : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, Real.log ((x + (j : ℝ))^2 + t^2) / 2

private def D (x : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, t / ((x + (j : ℝ))^2 + t^2)

private theorem derivL {x : ℝ} (hx : 0 < x) (n : ℕ) (t : ℝ) :
    HasDerivAt (L x n) (D x n t) t := by
  induction n with
  | zero => simpa [L, D] using (hasDerivAt_const t (0 : ℝ))
  | succ n ih =>
    have ha : 0 < x + (n : ℝ) := add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg n)
    have hq : 0 < (x + (n : ℝ))^2 + t^2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg t)
    have h : HasDerivAt (fun v : ℝ => (x + (n : ℝ))^2 + v^2) (2*t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add ((x + (n : ℝ))^2)
    have ht : HasDerivAt (fun v : ℝ => Real.log ((x + (n : ℝ))^2 + v^2) / 2)
        (t / ((x + (n : ℝ))^2 + t^2)) t := by
      convert (h.log hq.ne').div_const 2 using 1 <;> ring
    simpa only [L, D, Finset.sum_range_succ] using ih.add ht

private theorem telescoping_term (a t : ℝ) (ha : 1/8 ≤ a) :
    |t / (a^2 + t^2)| ≤ 18 * (|t| / (a + |t|) - |t| / (a + 1 + |t|)) := by
  have ht := abs_nonneg t
  have ha₀ : 0 < a := by linarith
  have hb : 0 < a + |t| := by linarith
  have hc : 0 < a + 1 + |t| := by linarith
  have hq := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha₀) (sq_nonneg t)
  have hm : (a + |t|) * (a + 1 + |t|) ≤ 18 * (a^2 + t^2) := by
    calc
      _ ≤ (a + |t|) * (9 * (a + |t|)) :=
        mul_le_mul_of_nonneg_left (by linarith) hb.le
      _ ≤ _ := by nlinarith only [sq_nonneg (a - |t|), sq_abs t]
  rw [abs_div, abs_of_pos hq]
  calc
    _ ≤ 18 * |t| / ((a + |t|) * (a + 1 + |t|)) := by
      apply (div_le_div_iff₀ hq (mul_pos hb hc)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hm ht]
    _ = _ := by field_simp [hb.ne', hc.ne'] <;> ring

private theorem boundD {x : ℝ} (hx : 1/8 ≤ x) (n : ℕ) (t : ℝ) :
    |D x n t| ≤ 18 := by
  have hs (k : ℕ) : |D x k t| ≤
      18 * (|t| / (x + |t|) - |t| / (x + (k : ℝ) + |t|)) := by
    induction k with
    | zero => simp [D]
    | succ k ih =>
      have hk := telescoping_term (x + (k : ℝ)) t
        (hx.trans (le_add_of_nonneg_right (Nat.cast_nonneg k)))
      rw [show D x (k+1) t = D x k t + t / ((x + (k : ℝ))^2 + t^2) by
        simp only [D, Finset.sum_range_succ], Nat.cast_succ, ← add_assoc x (k : ℝ) 1]
      exact (abs_add_le _ _).trans (by linarith only [ih, hk])
  have hp : 0 < x + |t| := by linarith [abs_nonneg t]
  have h₁ : |t| / (x + |t|) ≤ 1 := (div_le_one hp).mpr (by linarith)
  have h₂ : 0 ≤ |t| / (x + (n : ℝ) + |t|) :=
    div_nonneg (abs_nonneg _) (by linarith [Nat.cast_nonneg n])
  linarith only [hs n, h₁, h₂]

private theorem diff_bound {x : ℝ} (hx : 1/8 ≤ x) (n : ℕ) (u v : ℝ) :
    |L x n u - L x n v| ≤ 18 * |u-v| := by
  have hd := derivL (show 0 < x by linarith) n
  have hc : Continuous (L x n) := continuous_iff_continuousAt.mpr
    (fun t => (hd t).continuousAt)
  have H (a b : ℝ) (hab : a ≤ b) : |L x n b - L x n a| ≤ 18 * |b-a| := by
    rcases hab.eq_or_lt with rfl | hab'
    · simp
    obtain ⟨t, _, he⟩ := exists_hasDerivAt_eq_slope (L x n) (D x n) hab'
      hc.continuousOn (fun t _ => hd t)
    rw [← (eq_div_iff (sub_ne_zero.mpr hab'.ne')).mp he, abs_mul]
    exact mul_le_mul_of_nonneg_right (boundD hx n t) (abs_nonneg _)
  rcases le_total v u with h | h
  · exact H v u h
  · rw [abs_sub_comm (L x n u) (L x n v), abs_sub_comm u v]
    exact H u v h

private theorem prod_norm (z : ℂ) (hz : 0 < z.re) (n : ℕ) :
    (∏ j ∈ Finset.range n, ‖z + (j : ℂ)‖) = Real.exp (L z.re n z.im) := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
    have hsq : (z.re + (n : ℝ))^2 + z.im^2 = ‖z + (n : ℂ)‖^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [pow_two]
    have hn : 0 < ‖z + (n : ℂ)‖ := by
      apply norm_pos_iff.mpr
      intro he
      have h := congrArg Complex.re he
      simp at h
      linarith [Nat.cast_nonneg n]
    have ht : Real.exp (Real.log ((z.re + (n : ℝ))^2 + z.im^2) / 2) =
        ‖z + (n : ℂ)‖ := by
      rw [hsq, Real.log_pow]
      convert Real.exp_log hn using 2 <;> push_cast <;> ring
    rw [Finset.prod_range_succ, ih]
    simp only [L, Finset.sum_range_succ, Real.exp_add, ht]

private theorem seq_norm (z : ℂ) {n : ℕ} (hz : 0 < z.re) (hn : 0 < n) :
    ‖Complex.GammaSeq z n‖ =
      (n : ℝ)^z.re * (n.factorial : ℝ) / Real.exp (L z.re (n+1) z.im) := by
  have hp : ‖(n : ℂ)^z‖ = (n : ℝ)^z.re := by
    simpa using (show ‖((n : ℝ) : ℂ)^z‖ = (n : ℝ)^z.re from
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn))
  simp [Complex.GammaSeq, norm_div, norm_mul, norm_prod, hp, prod_norm z hz, mul_comm]

private theorem vertical (s w : ℂ) (hx : 1/8 ≤ s.re) (hw : w.re = s.re) :
    ‖Complex.Gamma w‖ ≤ ‖Complex.Gamma s‖ * Real.exp (18 * |w.im - s.im|) := by
  have hs₀ : 0 < s.re := by linarith
  have hw₀ : 0 < w.re := hw.symm ▸ hs₀
  have ht (z : ℂ) (hz : 0 < z.re) :
      Tendsto (Complex.GammaSeq z) atTop (𝓝 (Complex.Gamma z)) := by
    first
    | exact Complex.GammaSeq_tendsto_Gamma z
    | exact Complex.GammaSeq_tendsto_Gamma hz
    | exact Complex.GammaSeq_tendsto_Gamma z hz
    | exact?
  apply le_of_tendsto_of_tendsto (ht w hw₀).norm ((ht s hs₀).norm.mul_const _)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change ‖Complex.GammaSeq w n‖ ≤ ‖Complex.GammaSeq s n‖ * Real.exp _
  rw [seq_norm w hw₀ hn, seq_norm s hs₀ hn, hw]
  let B := (n : ℝ)^s.re * (n.factorial : ℝ)
  let A := L s.re (n+1) s.im
  let C := L s.re (n+1) w.im
  let e := 18 * |w.im - s.im|
  change B / Real.exp C ≤ (B / Real.exp A) * Real.exp e
  have hd : A - C ≤ e := by
    have h := diff_bound hx (n+1) s.im w.im
    rw [abs_sub_comm s.im w.im] at h
    exact (le_abs_self _).trans h
  calc
    _ = (B / Real.exp A) * Real.exp (A-C) := by
      rw [Real.exp_sub]
      field_simp [(Real.exp_pos A).ne', (Real.exp_pos C).ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd) (by dsimp [B]; positivity)

/-- Uniform gamma-ratio estimate for either shifted Mellin weight. On the
right integration line of real part `4000`, each gamma factor uses `k = 2000`. -/
theorem right_line_gamma_ratio (s w : ℂ) (k : ℕ) (hs : 1/8 ≤ s.re)
    (hw : w.re = s.re + (k : ℝ)) :
    ‖Complex.Gamma w / Complex.Gamma s‖ ≤
      (‖s‖ + (k : ℝ))^k * Real.exp (18 * |w.im - s.im|) := by
  have hshift (j : ℕ) : ‖Complex.Gamma (s + (j : ℂ))‖ ≤
      (‖s‖ + (j : ℝ))^j * ‖Complex.Gamma s‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hn : s + (j : ℂ) ≠ 0 := by
        intro he
        have h := congrArg Complex.re he
        simp at h
        linarith [Nat.cast_nonneg j]
      have hb : 0 ≤ ‖s‖ + (j : ℝ) := by positivity
      have hinc : ‖s‖ + (j : ℝ) ≤ ‖s‖ + ((j : ℝ) + 1) := by linarith
      have ha : ‖s + (j : ℂ)‖ ≤ ‖s‖ + (j : ℝ) := by
        simpa using norm_add_le s (j : ℂ)
      simp only [Nat.cast_succ, ← add_assoc s (j : ℂ) 1, Complex.Gamma_add_one hn, norm_mul]
      calc
        _ ≤ (‖s‖ + (j : ℝ)) * ((‖s‖ + (j : ℝ))^j * ‖Complex.Gamma s‖) :=
          mul_le_mul ha ih (norm_nonneg _) hb
        _ = (‖s‖ + (j : ℝ))^(j+1) * ‖Complex.Gamma s‖ := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hinc _) (norm_nonneg _)
  have hx : 1/8 ≤ (s + (k : ℂ)).re := by
    simpa using hs.trans (le_add_of_nonneg_right (Nat.cast_nonneg k))
  have hv := vertical (s + (k : ℂ)) w hx (by simpa using hw)
  have h : ‖Complex.Gamma w‖ ≤
      ((‖s‖ + (k : ℝ))^k * ‖Complex.Gamma s‖) * Real.exp (18 * |w.im - s.im|) := by
    simpa using hv.trans (mul_le_mul_of_nonneg_right (hshift k) (Real.exp_pos _).le)
  rw [norm_div]
  by_cases hn : Complex.Gamma s = 0
  · rw [hn, norm_zero, div_zero]
    positivity
  · apply (div_le_iff₀ (norm_pos_iff.mpr hn)).mpr
    calc
      _ ≤ _ := h
      _ = _ := by ring

end
end MellinGammaBound
```
