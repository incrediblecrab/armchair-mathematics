```lean
namespace PeriodFour

open Set Filter Topology MeasureTheory Metric

noncomputable section

def F (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (-s)
def D (s : ℂ) (x : ℝ) : ℂ := (-s) * (x : ℂ) ^ (-s - 1)
def DD (s : ℂ) (x : ℝ) : ℂ :=
  (-s) * ((-s - 1) * (x : ℂ) ^ ((-s - 1) - 1))
def block (s : ℂ) (a : ℝ) : ℂ :=
  F s a - 2 * F s (a + 1) + F s (a + 2)
def G (s : ℂ) : ℂ := ∑' k : ℕ, block s (4 * (k : ℝ) + 1)
def center (n : ℝ) : ℂ := 2 + (n : ℂ) * Complex.I
def q (s : ℂ) : ℂ := (2 : ℂ)^(-s)
def multiplier (s : ℂ) : ℂ := (1-q s)*(1-2*q s)

private theorem power_slope (p : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ p) (p * (x : ℂ) ^ (p - 1)) x := by
  by_cases hp : p = 0
  · subst p
    simpa using (hasDerivAt_const x (1 : ℂ))
  · exact hasDerivAt_ofReal_cpow_const hx.ne' hp

private theorem F_slope (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (F s) (D s x) x := power_slope (-s) hx

private theorem D_slope (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (D s) (DD s x) x :=
  (power_slope (-s - 1) hx).const_mul (-s)

private theorem shift_slope {f : ℝ → ℂ} {x : ℝ} {d : ℂ}
    (hf : HasDerivAt f d (x + 1)) :
    HasDerivAt (fun y : ℝ => f (y + 1)) d x := by
  have hi : HasDerivAt (fun y : ℝ => y + 1) 1 x := (hasDerivAt_id x).add_const 1
  simpa [Function.comp_def] using hf.scomp x hi

private theorem step_bound {f g : ℝ → ℂ} {a M : ℝ}
    (hf : ∀ x ∈ uIcc a (a + 1), HasDerivAt f (g x) x)
    (hg : ContinuousOn g (uIcc a (a + 1)))
    (hb : ∀ x ∈ Icc a (a + 1), ‖g x‖ ≤ M) :
    ‖f (a + 1) - f a‖ ≤ M := by
  have ha : a ≤ a + 1 := by linarith
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hf hg.intervalIntegrable]
  calc
    _ ≤ ∫ x in a..a+1, ‖g x‖ := intervalIntegral.norm_integral_le_integral_norm ha
    _ ≤ ∫ _ in a..a+1, M :=
      intervalIntegral.integral_mono_on ha hg.norm.intervalIntegrable intervalIntegrable_const hb
    _ = M := by simp

theorem DD_bound (s : ℂ) {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hs : -2 ≤ s.re) :
    ‖DD s x‖ ≤ ‖s‖ * ‖s + 1‖ * a ^ (-s.re - 2) := by
  have hx := ha.trans_le hax
  simp only [DD, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    Complex.sub_re, Complex.neg_re, Complex.one_re]
  rw [show -s - 1 = -(s + 1) by ring, norm_neg,
    show -s.re - 1 - 1 = -s.re - 2 by ring, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos ha hax (by linarith)) (by positivity)

theorem block_bound {s : ℂ} {a : ℝ} (ha : 0 < a) (hs : -2 ≤ s.re) :
    ‖block s a‖ ≤ ‖s‖ * ‖s + 1‖ * a ^ (-s.re - 2) := by
  have hu (b x : ℝ) (hx : x ∈ uIcc b (b + 1)) : b ≤ x := by
    rw [uIcc_of_le (by linarith : b ≤ b + 1)] at hx
    exact hx.1
  have hD (x : ℝ) (hx : a ≤ x) :
      ‖D s (x + 1) - D s x‖ ≤ ‖s‖ * ‖s + 1‖ * a ^ (-s.re - 2) := by
    apply step_bound (g := DD s)
    · intro y hy
      exact D_slope s (ha.trans_le (hx.trans (hu x y hy)))
    · intro y hy
      have hy' := ha.trans_le (hx.trans (hu x y hy))
      exact (continuousAt_const.mul (continuousAt_const.mul
        (power_slope ((-s - 1) - 1) hy').continuousAt)).continuousWithinAt
    · intro y hy
      exact DD_bound s ha (hx.trans hy.1) hs
  have he : block s a =
      (F s (a + 1 + 1) - F s (a + 1)) - (F s (a + 1) - F s a) := by
    rw [block, show a + 1 + 1 = a + 2 by ring]
    ring
  rw [he]
  apply step_bound (f := fun x => F s (x + 1) - F s x)
    (g := fun x => D s (x + 1) - D s x)
  · intro x hx
    have hp := ha.trans_le (hu a x hx)
    exact (shift_slope (F_slope s (by linarith : 0 < x + 1))).sub (F_slope s hp)
  · intro x hx
    have hp := ha.trans_le (hu a x hx)
    exact ((shift_slope (D_slope s (by linarith : 0 < x + 1))).sub
      (D_slope s hp)).continuousAt.continuousWithinAt
  · intro x hx
    exact hD x hx.1

def W (x : ℝ) : ℝ := (4*x+1) ^ (-(3/2) : ℝ)
private def V (x : ℝ) : ℝ := (4*x+1) ^ (-(1/2) : ℝ)

theorem strip_block_bound {s : ℂ} (hs : -(1/2 : ℝ) ≤ s.re) (k : ℕ) :
    ‖block s (4 * (k : ℝ) + 1)‖ ≤ ‖s‖ * ‖s + 1‖ * W k := by
  apply (block_bound (by positivity) (by linarith : -2 ≤ s.re)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    (by linarith)

private theorem weight_step (k : ℕ) :
    2 * W ((k : ℝ)+1) ≤ V k - V ((k : ℝ)+1) := by
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt V (-2 * W x) x := by
    have hi : HasDerivAt (fun y : ℝ => 4*y+1) 4 x := by
      simpa using ((hasDerivAt_id x).const_mul (4 : ℝ)).add_const 1
    have ho : HasDerivAt (fun y : ℝ => y ^ (-(1/2) : ℝ))
        ((-(1/2) : ℝ) * (4*x+1)^((-(1/2) : ℝ)-1)) (4*x+1) :=
      Real.hasDerivAt_rpow_const (Or.inl (by positivity))
    rw [show -2 * W x = ((-(1/2) : ℝ) * (4*x+1)^((-(1/2) : ℝ)-1))*4 by
      rw [show (-(1/2) : ℝ)-1 = -(3/2) by norm_num]
      unfold W
      ring]
    exact ho.comp x hi
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hlt : (k : ℝ) < (k : ℝ)+1 := by linarith
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope V (fun y => -2 * W y) hlt
    (fun y hy => (hd y (hk.trans hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => hd y (hk.trans hy.1.le))
  have hm : W ((k : ℝ)+1) ≤ W x := by
    unfold W
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) (by linarith [hx.2]) (by norm_num)
  rw [show (k : ℝ)+1-k = 1 by ring, div_one] at he
  linarith

private theorem weight_partial (n : ℕ) :
    2 * (∑ k ∈ Finset.range n, W ((k : ℝ)+1)) ≤ 1 - V n := by
  induction n with
  | zero => norm_num [V]
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith [weight_step n]

theorem weight_mass : Summable (fun k : ℕ => W k) ∧ (∑' k : ℕ, W k) ≤ 3/2 := by
  have hn (k : ℕ) : 0 ≤ W k := Real.rpow_nonneg (by positivity) _
  have hb (n : ℕ) : (∑ k ∈ Finset.range n, W k) ≤ 3/2 := by
    cases n with
    | zero => norm_num
    | succ n =>
      have hV : 0 ≤ V n := Real.rpow_nonneg (by positivity) _
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_succ, Nat.cast_zero, show W 0 = 1 by norm_num [W]]
      linarith [weight_partial n]
  have hs : Summable (fun k : ℕ => W k) := summable_of_sum_range_le hn hb
  exact ⟨hs, le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall hb)⟩

theorem series_bound {s : ℂ} (hs : -(1/2 : ℝ) ≤ s.re) :
    Summable (fun k : ℕ => ‖block s (4 * (k : ℝ)+1)‖) ∧
    ‖G s‖ ≤ (‖s‖ * ‖s + 1‖) * (3/2) := by
  have hmaj := weight_mass.1.mul_left (‖s‖ * ‖s+1‖)
  have hn := Summable.of_nonneg_of_le (fun k : ℕ => norm_nonneg (block s (4*(k:ℝ)+1)))
    (strip_block_bound hs) hmaj
  refine ⟨hn, ?_⟩
  calc
    ‖G s‖ ≤ ∑' k : ℕ, ‖block s (4*(k:ℝ)+1)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' k : ℕ, (‖s‖ * ‖s+1‖) * W k := hn.tsum_le_tsum (strip_block_bound hs) hmaj
    _ = (‖s‖ * ‖s+1‖) * ∑' k : ℕ, W k := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left weight_mass.2 (by positivity)

private theorem disk_factors {n : ℝ} {s : ℂ} (hs : s ∈ closedBall (center n) (5/2)) :
    -(1/2 : ℝ) ≤ s.re ∧ ‖s‖ * ‖s+1‖ ≤ (|n|+6)^2 := by
  have hd : ‖s - center n‖ ≤ 5/2 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hs
  have hr := (abs_le.mp ((Complex.abs_re_le_norm (s - center n)).trans hd)).1
  have hc : (center n).re = 2 := by simp [center]
  rw [Complex.sub_re, hc] at hr
  have hcN : ‖center n‖ ≤ 2 + |n| := by
    simpa [center, norm_mul, Real.norm_eq_abs] using norm_add_le (2 : ℂ) ((n : ℂ)*Complex.I)
  have hN : ‖s‖ ≤ |n|+9/2 := by
    have ht : ‖s‖ ≤ ‖s-center n‖+‖center n‖ := by
      simpa using norm_add_le (s-center n) (center n)
    linarith
  have hN' : ‖s+1‖ ≤ |n|+11/2 := by
    have ht : ‖s+1‖ ≤ ‖s‖+1 := by simpa using norm_add_le s 1
    linarith
  refine ⟨by linarith, ?_⟩
  rw [pow_two]
  exact mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by positivity)

theorem outer_disk_bound {n : ℝ} {s : ℂ} (hs : s ∈ closedBall (center n) (5/2)) :
    ‖G s‖ ≤ (3/2) * (|n|+6)^2 := by
  obtain ⟨ha, hb⟩ := disk_factors hs
  linarith only [(series_bound ha).2, hb]

theorem analytic_disk (t : ℝ) : AnalyticOnNhd ℂ G (ball (center t) (5/2)) := by
  let U := ball (center t) (5/2)
  have hu : IsOpen U := isOpen_ball
  have hpow (x : ℝ) (hx : 0 < x) : Differentiable ℂ (fun z : ℂ => F z x) := by
    simp only [F, Complex.cpow_def_of_ne_zero (show (x : ℂ) ≠ 0 by exact_mod_cast hx.ne')]
    fun_prop
  have hd (k : ℕ) : DifferentiableOn ℂ (fun z => block z (4*(k:ℝ)+1)) U :=
    (((hpow _ (by positivity)).sub (differentiable_const.mul (hpow _ (by positivity)))).add
      (hpow _ (by positivity))).differentiableOn
  have hdG : DifferentiableOn ℂ G U := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (weight_mass.1.mul_left ((|t|+6)^2)) hd hu
    intro k s hs
    obtain ⟨hr, hn⟩ := disk_factors (ball_subset_closedBall hs)
    exact (strip_block_bound hr k).trans (mul_le_mul_of_nonneg_right hn
      (Real.rpow_nonneg (by positivity) _))
  intro z hz
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  exact (hu.mem_nhds hz).mono (fun w hw => hdG.differentiableAt (hu.mem_nhds hw))

theorem finite_regroup (f : ℕ → ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range (4*N), f (j+1)) -
        3*(∑ j ∈ Finset.range (2*N), f (2*(j+1))) +
        2*(∑ j ∈ Finset.range N, f (4*(j+1))) =
      ∑ k ∈ Finset.range N, (f (4*k+1) - 2*f (4*k+2) + f (4*k+3)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 4*(n+1) = 4*n+1+1+1+1 by omega, show 2*(n+1) = 2*n+1+1 by omega]
    simp only [Finset.sum_range_succ]
    rw [show 2*(2*n+1) = 4*n+2 by omega,
      show 2*(2*n+1+1) = 4*n+4 by omega, show 4*(n+1) = 4*n+4 by omega]
    linear_combination ih

private def f (s : ℂ) (n : ℕ) : ℂ := (n : ℂ)^(-s)

private theorem f_mul (s : ℂ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    f s (m*n) = f s m * f s n := by
  have H (k : ℕ) (hk : 0 < k) : f s k = Complex.exp (((Real.log (k : ℝ) : ℝ) : ℂ) * (-s)) := by
    rw [f, Complex.cpow_def_of_ne_zero (by exact_mod_cast hk.ne'),
      Complex.ofReal_log (Nat.cast_nonneg k)]
    simp
  rw [H _ (Nat.mul_pos hm hn), H _ hm, H _ hn, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne'),
    Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem stretch (c : ℕ) (hc : 0 < c) : Tendsto (fun n : ℕ => c*n) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨b, fun n hn => hn.trans ?_⟩
  simpa using Nat.mul_le_mul_right n (show 1 ≤ c from hc)

private theorem dirichlet_limit {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, f s (j+1)) atTop (𝓝 (riemannZeta s)) := by
  have hZ : HasSum (f s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    simpa only [f, Complex.cpow_neg, one_div] using
      (Complex.summable_one_div_nat_cpow.mpr hs).hasSum
  have h0 : s ≠ 0 := by
    intro he
    simp [he] at hs
  have hf0 : f s 0 = 0 := by simp [f, h0]
  have hT : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b, fun n hn => by omega⟩)
  apply (hZ.tendsto_sum_nat.comp hT).congr
  intro n
  simp [Function.comp_def, Finset.sum_range_succ', hf0]

theorem identity_right {s : ℂ} (hs : 1 < s.re) : G s = multiplier s * riemannZeta s := by
  let Z := riemannZeta s
  have hZ := dirichlet_limit hs
  have hB := (series_bound (by linarith : -(1/2 : ℝ) ≤ s.re)).1.of_norm
  let P := fun n : ℕ => ∑ j ∈ Finset.range n, f s (j+1)
  have he (n : ℕ) :
      ∑ k ∈ Finset.range n, block s (4*(k : ℝ)+1) =
        P (4*n) - 3*(q s * P (2*n)) + 2*((q s * q s)*P n) := by
    have h₁ (k : ℕ) : block s (4*(k : ℝ)+1) =
        f s (4*k+1) - 2*f s (4*k+2) + f s (4*k+3) := by
      unfold block F f
      push_cast
      congr 1 <;> congr 1 <;> first | rfl | ring_nf
    have h₂ (j : ℕ) : f s (2*(j+1)) = q s * f s (j+1) := by
      simpa [f, q] using f_mul s (m := 2) (n := j+1) (by decide) (by omega)
    have h₄ (j : ℕ) : f s (4*(j+1)) = (q s * q s) * f s (j+1) := by
      rw [show 4*(j+1) = 2*(2*(j+1)) by omega, f_mul s (by decide) (by omega), h₂]
      simp [q, f, mul_assoc]
    simp_rw [h₁]
    rw [← finite_regroup]
    simp_rw [h₂, h₄]
    simp only [P, Finset.mul_sum]
  have hL : Tendsto (fun n => P (4*n) - 3*(q s * P (2*n)) + 2*((q s*q s)*P n))
      atTop (𝓝 (Z - 3*(q s*Z) + 2*((q s*q s)*Z))) :=
    ((hZ.comp (stretch 4 (by decide))).sub
      (((hZ.comp (stretch 2 (by decide))).const_mul (q s)).const_mul 3)).add
        ((hZ.const_mul (q s*q s)).const_mul 2)
  have hL' := hL.congr (fun n => (he n).symm)
  calc
    G s = _ := tendsto_nhds_unique hB.hasSum.tendsto_sum_nat hL'
    _ = _ := by unfold multiplier Z; ring

private theorem inv_sq_step (k : ℕ) :
    (1 : ℝ)/((k:ℝ)+3)^2 ≤ 1/((k:ℝ)+2) - 1/((k:ℝ)+3) := by
  have ha : 0 < (k : ℝ)+2 := by positivity
  have hb : 0 < (k : ℝ)+3 := by positivity
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

private theorem norm_center_term (t : ℝ) {j : ℕ} (hj : 0 < j) :
    ‖f (center t) j‖ = 1/(j : ℝ)^2 := by
  have he : (center t).re = 2 := by simp [center]
  have h : ‖((j : ℝ) : ℂ)^(-(center t))‖ = (j : ℝ)^(-((center t).re)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hj), Complex.neg_re]
  simpa [f, he, Real.rpow_neg (Nat.cast_nonneg j), one_div] using h

private theorem center_partial (t : ℝ) (n : ℕ) :
    ‖(∑ j ∈ Finset.range n, f (center t) (j+3))‖ ≤ 1/2 - 1/((n:ℝ)+2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    have hn := norm_center_term t (j := n+3) (by omega)
    push_cast at hn
    rw [hn, show (n : ℝ)+1+2 = (n:ℝ)+3 by ring]
    linarith [inv_sq_step n]

theorem zeta_center_lower (t : ℝ) : 1/4 ≤ ‖riemannZeta (center t)‖ := by
  have hZ := dirichlet_limit (show 1 < (center t).re by norm_num [center])
  let P := fun n : ℕ => ∑ j ∈ Finset.range n, f (center t) (j+1)
  have he (n : ℕ) : P (n+2) = 1 + f (center t) 2 +
      ∑ j ∈ Finset.range n, f (center t) (j+3) := by
    unfold P
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp [f]
    ring
  have hb (n : ℕ) : 1/4 ≤ ‖P (n+2)‖ := by
    have hz : (1 : ℂ) = P (n+2) - (f (center t) 2 +
        ∑ j ∈ Finset.range n, f (center t) (j+3)) := by rw [he]; ring
    have ht := norm_sub_le (P (n+2)) (f (center t) 2 +
        ∑ j ∈ Finset.range n, f (center t) (j+3))
    rw [← hz, norm_one] at ht
    have h₂ : ‖f (center t) 2‖ = 1/4 := by
      convert norm_center_term t (j := 2) (by decide) using 1 <;> norm_num
    have ht' := norm_add_le (f (center t) 2) (∑ j ∈ Finset.range n, f (center t) (j+3))
    linarith [center_partial t n, show 0 ≤ 1/((n:ℝ)+2) by positivity]
  have hT : Tendsto (fun n : ℕ => n+2) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b, fun n hn => by omega⟩)
  exact ge_of_tendsto (hZ.comp hT).norm (Eventually.of_forall hb)

theorem center_lower (t : ℝ) : 3/32 ≤ ‖G (center t)‖ := by
  have hq : ‖q (center t)‖ = 1/4 := by
    have h := norm_center_term t (j := 2) (by decide)
    norm_num [q, f] at h ⊢
    exact h
  have h₁ : 3/4 ≤ ‖1-q (center t)‖ := by
    have h := norm_add_le (1-q (center t)) (q (center t))
    rw [sub_add_cancel, norm_one, hq] at h
    linarith
  have h₂ : 1/2 ≤ ‖1-2*q (center t)‖ := by
    have h := norm_add_le (1-2*q (center t)) (2*q (center t))
    rw [sub_add_cancel, norm_one, norm_mul, hq] at h
    norm_num at h
    linarith
  rw [identity_right (show 1 < (center t).re by norm_num [center]), multiplier, norm_mul, norm_mul]
  calc
    (3/32 : ℝ) = (3/4)*(1/2)*(1/4) := by norm_num
    _ ≤ _ := mul_le_mul (mul_le_mul h₁ h₂ (by norm_num) (norm_nonneg _)) (zeta_center_lower t)
      (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem analytic_multiplier (s : ℂ) : AnalyticAt ℂ multiplier s := by
  unfold multiplier q
  simp only [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
  fun_prop

theorem analytic_zeta {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have he : ∀ᶠ z : ℂ in 𝓝 s, z ∈ ({1} : Set ℂ)ᶜ :=
    isClosed_singleton.isOpen_compl.mem_nhds hs
  exact he.mono (fun z hz => differentiableAt_riemannZeta hz)

theorem disk_eq (t : ℝ) (ht : 3 ≤ t) :
    EqOn G (fun z => multiplier z * riemannZeta z) (ball (center t) (5/2)) := by
  have hzeta : AnalyticOnNhd ℂ riemannZeta (ball (center t) (5/2)) := by
    intro z hz
    apply analytic_zeta
    rintro rfl
    have hd : ‖1 - center t‖ < 5/2 := by simpa only [mem_ball, dist_eq_norm] using hz
    have h := (Complex.abs_im_le_norm (1-center t)).trans_lt hd
    simp [center, abs_of_nonneg (by linarith : 0 ≤ t)] at h
    linarith
  apply (analytic_disk t).eqOn_of_preconnected_of_eventuallyEq
    (fun z hz => (analytic_multiplier z).mul (hzeta z hz))
    isPreconnected_ball (mem_ball_self (by norm_num : (0 : ℝ) < 5/2))
  have hr : ∀ᶠ z : ℂ in 𝓝 (center t), 1 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 1 < (center t).re by norm_num [center])
  exact hr.mono (fun z hz => identity_right hz)

theorem multiplier_ne_zero {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    multiplier s ≠ 0 := by
  have hn : ‖q s‖ = (2 : ℝ)^(-s.re) := by
    calc
      ‖q s‖ = ‖((2 : ℝ) : ℂ)^(-s)‖ := by norm_num [q]
      _ = _ := by rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2),
        Complex.neg_re]
  have hh : ‖q s‖ < 1 := by
    rw [hn]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show -s.re < 0 by linarith)
  have hl : (1/2 : ℝ) < ‖q s‖ := by
    rw [hn]
    convert Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show (-1 : ℝ) < -s.re by linarith) using 1 <;> norm_num
  apply mul_ne_zero
  · apply sub_ne_zero.mpr
    intro he
    rw [← he, norm_one] at hh
    exact lt_irrefl _ hh
  · apply sub_ne_zero.mpr
    intro he
    have he' := congrArg (fun z : ℂ => ‖z‖) he
    simp only [norm_one, norm_mul] at he'
    norm_num at he'
    linarith

theorem slab_in_inner {t : ℝ} {z : ℂ} (hz : IsNontrivialZero z)
    (hslab : |z.im - t| ≤ 1/2) : z ∈ closedBall (center t) (33/16) := by
  obtain ⟨_, h₀, h₁⟩ := hz
  have hRe : (z.re - 2)^2 ≤ 4 := by
    nlinarith [mul_nonneg h₀.le (show 0 ≤ 4-z.re by linarith)]
  have hIm : (z.im - t)^2 ≤ (1/2 : ℝ)^2 := by
    nlinarith only [sq_abs (z.im-t), mul_self_le_mul_self (abs_nonneg _) hslab]
  rw [mem_closedBall, dist_eq_norm]
  have hsq := Complex.sq_norm (z-center t)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hsq
  have hr : (center t).re = 2 := by simp [center]
  have hi : (center t).im = t := by simp [center]
  rw [hr, hi] at hsq
  nlinarith only [hRe, hIm, hsq, norm_nonneg (z-center t)]

end
end PeriodFour
```
