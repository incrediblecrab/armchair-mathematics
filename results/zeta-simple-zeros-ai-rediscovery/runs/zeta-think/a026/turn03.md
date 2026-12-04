```lean
namespace MellinGammaBound

open Filter MeasureTheory
open scoped Topology

noncomputable section

private def L (x : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, Real.log ((x + (j : ℝ))^2 + t^2) / 2

private def D (x : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, t / ((x + (j : ℝ))^2 + t^2)

private theorem derivL {x : ℝ} (hx : 0 < x) (n : ℕ) (t : ℝ) :
    HasDerivAt (L x n) (D x n t) t := by
  induction n with
  | zero =>
    rw [show L x 0 = fun _ : ℝ => 0 by funext v; simp [L]]
    simpa [D] using (hasDerivAt_const t (0 : ℝ))
  | succ n ih =>
    have ha : 0 < x + (n : ℝ) := add_pos_of_pos_of_nonneg hx (Nat.cast_nonneg n)
    have hq : 0 < (x + (n : ℝ))^2 + t^2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg t)
    have h : HasDerivAt (fun v : ℝ => (x + (n : ℝ))^2 + v^2) (2*t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add ((x + (n : ℝ))^2)
    have ht : HasDerivAt (fun v : ℝ => Real.log ((x + (n : ℝ))^2 + v^2) / 2)
        (t / ((x + (n : ℝ))^2 + t^2)) t := by
      convert (h.log hq.ne').div_const 2 using 1 <;> ring
    have he : L x (n+1) =
        L x n + (fun v : ℝ => Real.log ((x + (n : ℝ))^2 + v^2) / 2) := by
      funext v
      simp only [Pi.add_apply, L, Finset.sum_range_succ]
    rw [he]
    simpa only [D, Finset.sum_range_succ] using ih.add ht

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
    div_nonneg (abs_nonneg _) (by linarith [show 0 ≤ (n : ℝ) from Nat.cast_nonneg n])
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
      linarith [show 0 ≤ (n : ℝ) from Nat.cast_nonneg n]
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
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos
      (show 0 < (n : ℝ) by exact_mod_cast hn) z
  simp [Complex.GammaSeq, norm_prod, hp, prod_norm z hz]

private theorem vertical (s w : ℂ) (hx : 1/8 ≤ s.re) (hw : w.re = s.re) :
    ‖Complex.Gamma w‖ ≤ ‖Complex.Gamma s‖ * Real.exp (18 * |w.im - s.im|) := by
  have hs₀ : 0 < s.re := by linarith
  have hw₀ : 0 < w.re := hw.symm ▸ hs₀
  apply le_of_tendsto_of_tendsto (Complex.GammaSeq_tendsto_Gamma w).norm
    ((Complex.GammaSeq_tendsto_Gamma s).norm.mul_const _)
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
      field_simp [(Real.exp_pos A).ne', (Real.exp_pos C).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd) (by dsimp [B]; positivity)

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
        linarith [show 0 ≤ (j : ℝ) from Nat.cast_nonneg j]
      have hb : 0 ≤ ‖s‖ + (j : ℝ) := by positivity
      have hinc : ‖s‖ + (j : ℝ) ≤ ‖s‖ + ((j : ℝ) + 1) := by linarith
      have ha : ‖s + (j : ℂ)‖ ≤ ‖s‖ + (j : ℝ) := by
        simpa using norm_add_le s (j : ℂ)
      simp only [Nat.cast_succ, ← add_assoc s (j : ℂ) 1,
        Complex.Gamma_add_one (s + (j : ℂ)) hn, norm_mul]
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

private abbrev pt (y : ℝ) : ℂ := ⟨4000, y⟩
private abbrev halfPt (y : ℝ) : ℂ := ⟨2000, y/2⟩

def rightIntegrand (s₁ s₂ : ℂ) (x y : ℝ) : ℂ :=
  Complex.exp ((pt y)^2) / pt y * (x : ℂ)^(-(pt y)) *
    ((Complex.Gamma (s₁ + halfPt y) / Complex.Gamma s₁) *
     (Complex.Gamma (s₂ + halfPt y) / Complex.Gamma s₂))

private theorem rearrange (p q r s : ℝ) :
    (p*q)*((r*s)*(r*s)) = ((r*r)*q)*(p*(s*s)) := by ring

theorem right_line_majorant (s₁ s₂ : ℂ) (T x y : ℝ) (hx : 0 < x)
    (h₁ : 1/8 ≤ s₁.re) (h₂ : 1/8 ≤ s₂.re)
    (b₁ : ‖s₁‖ + 2000 ≤ T) (b₂ : ‖s₂‖ + 2000 ≤ T) :
    ‖rightIntegrand s₁ s₂ x y‖ ≤ (T/x)^(4000 : ℕ) *
      (Real.exp ((4000 : ℝ)^2 + 162) * Real.exp (-(1/2 : ℝ)*y^2)) := by
  have hT : 0 ≤ T := (show 0 ≤ ‖s₁‖ + 2000 by positivity).trans b₁
  let A := T^(2000 : ℕ)
  let e := Real.exp (9*|y|)
  have hg (z : ℂ) (hz : 1/8 ≤ z.re) (hb : ‖z‖ + 2000 ≤ T) :
      ‖Complex.Gamma (z + halfPt y) / Complex.Gamma z‖ ≤ A*e := by
    have H := right_line_gamma_ratio z (z + halfPt y) 2000 hz (by
      change z.re + 2000 = z.re + ((2000 : ℕ) : ℝ)
      norm_num)
    have he : 18 * |(z + halfPt y).im - z.im| = 9*|y| := by
      change 18 * |z.im + y/2 - z.im| = _
      rw [show z.im + y/2 - z.im = y/2 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [he] at H
    exact H.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hb 2000) (Real.exp_pos _).le)
  have hc : ‖(x : ℂ)^(-(pt y))‖ = (x^(4000 : ℕ))⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    change x ^ (-(4000 : ℝ)) = _
    exact (Real.rpow_neg hx.le _).trans
      (congrArg (fun a : ℝ => a⁻¹) (Real.rpow_natCast x 4000))
  have hv : (1 : ℝ) ≤ ‖pt y‖ :=
    (show (1 : ℝ) ≤ 4000 by norm_num).trans (Complex.re_le_norm (pt y))
  have hE : ‖Complex.exp ((pt y)^2) / pt y‖ ≤ Real.exp ((4000 : ℝ)^2-y^2) := by
    have hs : ((pt y)^2).re = (4000 : ℝ)^2-y^2 := by
      simp only [pow_two, Complex.mul_re, pt]
    rw [norm_div, Complex.norm_exp, hs]
    exact div_le_self (Real.exp_pos _).le hv
  have hG : Real.exp ((4000 : ℝ)^2-y^2) * (e*e) ≤
      Real.exp ((4000 : ℝ)^2 + 162) * Real.exp (-(1/2 : ℝ)*y^2) := by
    dsimp only [e]
    rw [← Real.exp_add (9*|y|) (9*|y|), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [sq_nonneg (|y|-18), sq_abs y]
  simp only [rightIntegrand, norm_mul, hc]
  calc
    _ ≤ (Real.exp ((4000 : ℝ)^2-y^2) * (x^(4000 : ℕ))⁻¹) * ((A*e)*(A*e)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hE (by positivity))
        (mul_le_mul (hg s₁ h₁ b₁) (hg s₂ h₂ b₂) (norm_nonneg _)
          (by dsimp only [A, e]; positivity))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    _ = (T/x)^(4000 : ℕ) * (Real.exp ((4000 : ℝ)^2-y^2) * (e*e)) := by
      have hpow : T^(4000 : ℕ) = A*A := pow_add T 2000 2000
      have hscale : (T/x)^(4000 : ℕ) = (A*A)*(x^(4000 : ℕ))⁻¹ := by
        rw [div_pow, div_eq_mul_inv, hpow]
      exact (rearrange _ _ A e).trans
        (congrArg (fun u : ℝ => u * (Real.exp ((4000 : ℝ)^2-y^2) * (e*e))) hscale.symm)
    _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)

private theorem continuous_coord (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun y => (⟨a, f y⟩ : ℂ)) := by
  have he : (fun y => (⟨a, f y⟩ : ℂ)) =
      fun y => (a : ℂ) + (f y : ℂ) * Complex.I := by
    funext y
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [he]
  exact continuous_const.add ((Complex.continuous_ofReal.comp hf).mul continuous_const)

private theorem gamma_cont_pos {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt Complex.Gamma z := by
  have hn : ∀ n : ℕ, z ≠ -(n : ℂ) := by
    intro n he
    have h := congrArg Complex.re he
    simp at h
    linarith [show 0 ≤ (n : ℝ) from Nat.cast_nonneg n]
  have h : DifferentiableAt ℂ Complex.Gamma z := by
    first
    | exact Complex.differentiableAt_Gamma z hn
    | exact Complex.differentiableAt_Gamma hn
    | exact Complex.differentiableAt_Gamma_of_re_pos hz
    | exact?
  exact h.continuousAt

private theorem continuous_integrand (s₁ s₂ : ℂ) {x : ℝ} (hx : 0 < x)
    (h₁ : 1/8 ≤ s₁.re) (h₂ : 1/8 ≤ s₂.re) : Continuous (rightIntegrand s₁ s₂ x) := by
  have hp : Continuous pt := continuous_coord 4000 continuous_id
  have hh : Continuous halfPt := continuous_coord 2000 (continuous_id.div_const (2 : ℝ))
  have hn : ∀ y : ℝ, pt y ≠ 0 := by
    intro y hy
    have he := congrArg Complex.re hy
    norm_num [pt] at he
  have hpow : Continuous (fun y : ℝ => (x : ℂ)^(-(pt y))) := by
    have hne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    first
    | exact (Complex.continuous_const_cpow hne).comp hp.neg
    | simp_rw [Complex.cpow_def_of_ne_zero hne]
      exact Complex.continuous_exp.comp (continuous_const.mul hp.neg)
    | simp only [Complex.cpow_def, if_neg hne]
      exact Complex.continuous_exp.comp (continuous_const.mul hp.neg)
  have hgamma (z : ℂ) (hz : 1/8 ≤ z.re) :
      Continuous (fun y => Complex.Gamma (z + halfPt y) / Complex.Gamma z) := by
    have hg : Continuous (fun y : ℝ => Complex.Gamma (z + halfPt y)) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      have hpos : 0 < (z + halfPt y).re := by
        change 0 < z.re + 2000
        linarith
      have hc : Continuous (fun v : ℝ => z + halfPt v) := continuous_const.add hh
      exact (gamma_cont_pos hpos).comp y hc.continuousAt
    exact hg.div_const _
  exact ((((Complex.continuous_exp.comp (hp.pow 2)).div hp hn).mul hpow).mul
    ((hgamma s₁ h₁).mul (hgamma s₂ h₂)))

theorem gaussian_right_line_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (s₁ s₂ : ℂ) (T x : ℝ), 0 < x →
      1/8 ≤ s₁.re → 1/8 ≤ s₂.re → ‖s₁‖ + 2000 ≤ T → ‖s₂‖ + 2000 ≤ T →
      Integrable (rightIntegrand s₁ s₂ x) ∧
      ‖∫ y : ℝ, rightIntegrand s₁ s₂ x y‖ ≤ C * (T/x)^(4000 : ℕ) := by
  let g : ℝ → ℝ := fun y =>
    Real.exp ((4000 : ℝ)^2 + 162) * Real.exp (-(1/2 : ℝ)*y^2)
  have hi₀ : Integrable (fun y : ℝ => Real.exp (-(1/2 : ℝ)*y^2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/2)
  have hi : Integrable g := hi₀.const_mul _
  refine ⟨1 + |∫ y : ℝ, g y|, by positivity, ?_⟩
  intro s₁ s₂ T x hx h₁ h₂ b₁ b₂
  have hT : 0 ≤ T := (show 0 ≤ ‖s₁‖ + 2000 by positivity).trans b₁
  let B := (T/x)^(4000 : ℕ)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have he (y : ℝ) : ‖rightIntegrand s₁ s₂ x y‖ ≤ B * g y :=
    right_line_majorant s₁ s₂ T x y hx h₁ h₂ b₁ b₂
  refine ⟨(hi.const_mul B).mono' (continuous_integrand s₁ s₂ hx h₁ h₂).aestronglyMeasurable
    (Filter.Eventually.of_forall he), ?_⟩
  calc
    _ ≤ ∫ y : ℝ, B * g y :=
      norm_integral_le_of_norm_le (hi.const_mul B) (Filter.Eventually.of_forall he)
    _ = B * ∫ y : ℝ, g y := integral_const_mul _ _
    _ ≤ _ := by
      rw [mul_comm (1 + |∫ y : ℝ, g y|)]
      exact mul_le_mul_of_nonneg_left (by linarith only [le_abs_self (∫ y : ℝ, g y)]) hB

def gammaArg (a : ℂ) (t : ℝ) : ℂ :=
  ((1/4 : ℝ) : ℂ) + ((1/2 : ℝ) : ℂ)*a + ((t/2 : ℝ) : ℂ)*Complex.I

/-- Uniform in the shifts and in either sign of the ordinate. Taking `x = mn`
gives the pointwise hypothesis for truncating the Gaussian Mellin weights. -/
theorem shifted_right_line_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (T t x : ℝ) (a b : ℂ),
      2001 ≤ T → |t| ≤ 2*T → 0 < x → ‖a‖ ≤ 1/4 → ‖b‖ ≤ 1/4 →
      let f := rightIntegrand (gammaArg a t) (gammaArg b (-t)) (Real.pi*x)
      Integrable f ∧ ‖(∫ y : ℝ, f y) / ((2*Real.pi : ℝ) : ℂ)‖ ≤ C*(T/x)^(4000 : ℕ) := by
  obtain ⟨C, hC, H⟩ := gaussian_right_line_bound
  refine ⟨C, hC, ?_⟩
  intro T t x a b hlarge ht hx ha hb
  have hT : 0 ≤ T := by linarith
  have harg (d : ℂ) (u : ℝ) (hd : ‖d‖ ≤ 1/4) (hu : |u| ≤ 2*T) :
      1/8 ≤ (gammaArg d u).re ∧ ‖gammaArg d u‖ + 2000 ≤ 2*T := by
    have hr : -d.re ≤ ‖d‖ := by simpa using Complex.re_le_norm (-d)
    have hre : (gammaArg d u).re = 1/4 + (1/2)*d.re := by
      simp [gammaArg, Complex.mul_re]
    have hnorm : ‖gammaArg d u‖ ≤ 1/4 + (1/2)*‖d‖ + |u|/2 := by
      calc
        _ ≤ ‖((1/4 : ℝ) : ℂ) + ((1/2 : ℝ) : ℂ)*d‖ + ‖((u/2 : ℝ) : ℂ)*Complex.I‖ :=
          norm_add_le _ _
        _ ≤ (‖((1/4 : ℝ) : ℂ)‖ + ‖((1/2 : ℝ) : ℂ)*d‖) + ‖((u/2 : ℝ) : ℂ)*Complex.I‖ :=
          add_le_add_right (norm_add_le _ _) _
        _ = _ := by norm_num [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div]
    constructor <;> linarith
  obtain ⟨h₁, b₁⟩ := harg a t ha ht
  obtain ⟨h₂, b₂⟩ := harg b (-t) hb (by simpa using ht)
  obtain ⟨hi, hbound⟩ := H (gammaArg a t) (gammaArg b (-t)) (2*T) (Real.pi*x)
    (mul_pos Real.pi_pos hx) h₁ h₂ b₁ b₂
  refine ⟨hi, ?_⟩
  have hden : 1 ≤ ‖((2*Real.pi : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith [Real.pi_gt_three]
  have hscale : (2*T)/(Real.pi*x) ≤ T/x := by
    apply (div_le_div_iff₀ (mul_pos Real.pi_pos hx) hx).mpr
    calc
      (2*T)*x = 2*(T*x) := by ring
      _ ≤ Real.pi*(T*x) := mul_le_mul_of_nonneg_right
        (by linarith [Real.pi_gt_three]) (mul_nonneg hT hx.le)
      _ = _ := by ring
  rw [norm_div]
  exact (div_le_self (norm_nonneg _) hden).trans
    (hbound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscale _) hC.le))

end
end MellinGammaBound
```
