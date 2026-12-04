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
  have hC : Differentiable ℂ (fun _ : ℂ => (2 : ℂ)) := by fun_prop
  have hd (k : ℕ) : DifferentiableOn ℂ (fun z => block z (4*(k:ℝ)+1)) U := by
    let x := 4*(k:ℝ)+1
    have hx : 0 < x := by dsimp [x]; positivity
    exact (((hpow x hx).sub (hC.mul (hpow (x+1) (by linarith)))).add
      (hpow (x+2) (by linarith))).differentiableOn
  have hdG : DifferentiableOn ℂ G U := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (weight_mass.1.mul_left ((|t|+6)^2)) hd hu
    intro k s hs
    obtain ⟨hr, hn⟩ := disk_factors (ball_subset_closedBall hs)
    exact (strip_block_bound hr k).trans (mul_le_mul_of_nonneg_right hn
      (Real.rpow_nonneg (by positivity) _))
  intro z hz
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have hev : ∀ᶠ w in 𝓝 z, w ∈ U := hu.mem_nhds hz
  exact hev.mono (fun w hw => hdG.differentiableAt (hu.mem_nhds hw))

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
    change HasSum (fun n : ℕ => (n : ℂ)^(-s)) _
    simpa only [Complex.cpow_neg, one_div] using
      (Complex.summable_one_div_nat_cpow.mpr hs).hasSum
  have h0 : s ≠ 0 := by
    intro he
    norm_num [he] at hs
  have hf0 : f s 0 = 0 := by simp [f, h0]
  have hT : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b, fun n hn => by omega⟩)
  apply (hZ.tendsto_sum_nat.comp hT).congr
  intro n
  simp [Finset.sum_range_succ', hf0]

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

private theorem transfer_order {t : ℝ} (ht : 3 ≤ t) {z : ℂ}
    (hz : z ∈ ball (center t) (5/2)) (hzero : IsNontrivialZero z)
    {k : ℕ} (hk : analyticOrderAt G z = (k : ℕ∞)) :
    analyticOrderAt riemannZeta z = (k : ℕ∞) := by
  obtain ⟨g, hg, hg₀, he⟩ := ((analytic_disk t z hz).analyticOrderAt_eq_natCast).mp hk
  have hu := multiplier_ne_zero hzero.2.1 hzero.2.2
  have hn : z ≠ 1 := by
    intro h
    have := hzero.2.2
    simpa [h] using this
  apply (analytic_zeta hn).analyticOrderAt_eq_natCast.mpr
  refine ⟨fun w => g w / multiplier w, hg.div (analytic_multiplier z) hu,
    div_ne_zero hg₀ hu, ?_⟩
  have hU : ∀ᶠ w in 𝓝 z, w ∈ ball (center t) (5/2) := isOpen_ball.mem_nhds hz
  have hV : ∀ᶠ w in 𝓝 z, multiplier w ≠ 0 :=
    (analytic_multiplier z).continuousAt.eventually_ne hu
  filter_upwards [he, hU, hV] with w hew hw hw'
  have hid := disk_eq t ht hw
  change G w = multiplier w * riemannZeta w at hid
  simp only [smul_eq_mul] at hew ⊢
  calc
    riemannZeta w = G w / multiplier w := (eq_div_iff hw').mpr (by rw [hid]; ring)
    _ = _ := by rw [hew]; ring

theorem weighted_slab {t : ℝ} (ht : 3 ≤ t) (S : Finset ℂ)
    (hS : ∀ z ∈ S, IsNontrivialZero z ∧ |z.im-t| ≤ 1/2) :
    (∑ z ∈ S, (zetaZeroOrder z : ℝ)) * Real.log (6/5) ≤
      Real.log 16 + 2*Real.log (|t|+6) := by
  classical
  let c := center t
  let R : ℝ := 99/40
  let M : ℝ := (3/2)*(|t|+6)^2
  have hR : 0 ≤ R := by norm_num [R]
  have hU {z : ℂ} (hz : z ∈ closedBall c R) : z ∈ ball (center t) (5/2) :=
    lt_of_le_of_lt (mem_closedBall.mp hz) (by norm_num [R])
  have hf : AnalyticOnNhd ℂ G (closedBall c R) := fun z hz => analytic_disk t z (hU hz)
  have hcR : c ∈ closedBall c R := mem_closedBall_self hR
  have hc : G c ≠ 0 := by
    have h := center_lower t
    change 3/32 ≤ ‖G c‖ at h
    intro he
    norm_num [he] at h
  let d := MeromorphicOn.divisor G (closedBall c R)
  let w := fun z : ℂ => (d z : ℝ) * Real.log (R * ‖c-z‖⁻¹)
  have hfin := d.finiteSupport (isCompact_closedBall c R)
  let A := hfin.toFinset
  have hA (z : ℂ) : z ∈ A ↔ d z ≠ 0 := hfin.mem_toFinset
  have hb (z : ℂ) (hz : z ∈ A) : z ∈ closedBall c R :=
    d.supportWithinDomain ((hA z).mp hz)
  have hd {z : ℂ} {r : ℝ} (hz : z ∈ closedBall c r) : ‖c-z‖ ≤ r := by
    rw [← dist_eq_norm, dist_comm]
    exact hz
  have ratio {z : ℂ} (hz : z ≠ c) {L : ℝ} (h : L*‖c-z‖ ≤ R) :
      L ≤ R * ‖c-z‖⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm))).mpr h
  have hInner {z : ℂ} (hz : z ∈ S) : z ∈ closedBall c (33/16) :=
    slab_in_inner (hS z hz).1 (hS z hz).2
  have hOuter {z : ℂ} (hz : z ∈ S) : z ∈ closedBall c R :=
    closedBall_subset_closedBall (by norm_num [R] : (33/16 : ℝ) ≤ R) (hInner hz)
  have hroot {z : ℂ} (hz : z ∈ S) : G z = 0 := by
    have he := disk_eq t ht (hU (hOuter hz))
    simpa [(hS z hz).1.1] using he
  have hsub : S ⊆ A := by
    intro z hz
    obtain ⟨k, hk, hpos⟩ := EtaCrossings.divisor_nat_on_disk hf hcR hc (hOuter hz)
    apply (hA z).mpr
    change MeromorphicOn.divisor G (closedBall c R) z ≠ 0
    rw [hk]
    exact_mod_cast (show k ≠ 0 by have := hpos (hroot hz); omega)
  have heq {z : ℂ} (hz : z ∈ S) : (d z : ℝ) = (zetaZeroOrder z : ℝ) := by
    have hnt : analyticOrderAt G z ≠ ⊤ := by
      intro hh
      exact hc (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_closedBall (hOuter hz) (analyticOrderAt_eq_top.mp hh) hcR)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℕ∞) = analyticOrderAt G z :=
      WithTop.ne_top_iff_exists.mp hnt
    have hd' : d z = (k : ℤ) := by
      change MeromorphicOn.divisor G (closedBall c R) z = _
      rw [hf.meromorphicOn.divisor_apply (hOuter hz),
        (hf z (hOuter hz)).meromorphicOrderAt_eq, ← hk]
      rfl
    have ho := transfer_order ht (hU (hOuter hz)) (hS z hz).1 hk.symm
    simp [hd', zetaZeroOrder, ho]
  have hlow (z : ℂ) (hz : z ∈ S) :
      (zetaZeroOrder z : ℝ)*Real.log (6/5) ≤ w z := by
    have hne : z ≠ c := fun he => hc (he ▸ hroot hz)
    have hrat : 6/5 ≤ R*‖c-z‖⁻¹ := ratio hne (by dsimp [R]; linarith [hd (hInner hz)])
    dsimp only [w]
    rw [heq hz]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hrat) (Nat.cast_nonneg _)
  have hnon (z : ℂ) (hz : z ∈ A) : 0 ≤ w z := by
    by_cases he : z = c
    · simp [w, he]
    obtain ⟨k, hk, _⟩ := EtaCrossings.divisor_nat_on_disk hf hcR hc (hb z hz)
    have hD : 0 ≤ d z := by change 0 ≤ MeromorphicOn.divisor _ _ _; rw [hk]; positivity
    exact mul_nonneg (by exact_mod_cast hD)
      (Real.log_nonneg (ratio he (by simpa using hd (hb z hz))))
  have hcount : (∑ z ∈ S, (zetaZeroOrder z : ℝ))*Real.log (6/5) ≤ ∑ᶠ z, w z := by
    rw [finsum_eq_sum_of_support_subset w (s := A) (by
      intro z hz
      apply (hA z).mpr
      intro he
      exact hz (by simp [w, he])), Finset.sum_mul]
    exact (Finset.sum_le_sum hlow).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun z hz _ => hnon z hz))
  have ha := abs_of_nonneg hR
  have hf' : AnalyticOnNhd ℂ G (closedBall c |R|) := by rwa [ha]
  have hj := hf'.circleAverage_log_norm (R := R) hc
  rw [ha] at hj
  change Real.circleAverage (fun z => Real.log ‖G z‖) c R =
    (∑ᶠ z, w z) + Real.log ‖G c‖ at hj
  have hi : CircleIntegrable (fun z => Real.log ‖G z‖) c R := by
    apply MeromorphicOn.circleIntegrable_log_norm
    rw [ha]
    intro z hz
    exact hf.meromorphicOn z (mem_sphere.mp hz).le
  have hM : 1 ≤ M := by
    dsimp [M]
    nlinarith [abs_nonneg t, sq_nonneg (|t|)]
  have hu : Real.circleAverage (fun z => Real.log ‖G z‖) c R ≤ Real.log M := by
    rw [← Real.circleAverage_const (Real.log M) c R]
    apply Real.circleAverage_mono hi (ContinuousOn.circleIntegrable hR continuousOn_const)
    intro z hz
    rw [ha] at hz
    by_cases he : G z = 0
    · simpa [he] using Real.log_nonneg hM
    · exact Real.log_le_log (norm_pos_iff.mpr he) (outer_disk_bound
        (ball_subset_closedBall (hU (mem_closedBall.mpr (mem_sphere.mp hz).le))))
  rw [hj] at hu
  have hl : Real.log (3/32) ≤ Real.log ‖G c‖ :=
    Real.log_le_log (by norm_num) (center_lower t)
  calc
    _ ≤ Real.log M - Real.log (3/32) := by linarith
    _ = _ := by
      rw [← Real.log_div (by linarith : M ≠ 0) (by norm_num),
        show M/(3/32) = 16*(|t|+6)^2 by dsimp [M]; ring,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num

private theorem log_margin : 2 < 11 * Real.log (6/5) := by
  have h : Real.exp 1 < 27183/10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h' := mul_self_lt_mul_self (Real.exp_pos 1).le h
  have hp : (Real.exp 1)^2 < (6/5 : ℝ)^11 := by
    calc
      _ < (27183/10000 : ℝ)^2 := by simpa only [pow_two] using h'
      _ < _ := by norm_num
  have hh := Real.log_lt_log (by positivity) hp
  rw [Real.log_pow, Real.log_exp, Real.log_pow] at hh
  simpa using hh

private def mass (S : Finset ℂ) := ∑ z ∈ S, (zetaZeroOrder z : ℝ)

private theorem count_from_support {T : ℝ} (S : Finset ℂ)
    (hs : Function.support ((nontrivialZerosUpTo T).indicator zetaZeroOrder) ⊆ (S : Set ℂ))
    (hm : ∀ z ∈ S, z ∈ nontrivialZerosUpTo T) : (zeroCount T : ℝ) = mass S := by
  rw [zeroCount, finsum_mem_def, finsum_eq_sum_of_support_subset _ hs, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Set.indicator_of_mem (hm z hz)]

theorem count_bound {T : ℝ} (hT : 12 ≤ T) :
    (zeroCount T : ℝ)*Real.log (6/5) ≤ (zeroCount 3 : ℝ)*Real.log (6/5) +
      T * (Real.log 16 + 2*Real.log 2 + 2*Real.log T) := by
  classical
  let L := Real.log (6/5)
  let B := Real.log 16 + 2*Real.log 2 + 2*Real.log T
  have hB : 0 ≤ B := by
    dsimp [B]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16),
      Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Real.log_nonneg (by linarith : 1 ≤ T)]
  have hL : 0 ≤ L := Real.log_nonneg (by norm_num)
  let g := (nontrivialZerosUpTo T).indicator zetaZeroOrder
  by_cases hf : (Function.support g).Finite
  · let A := hf.toFinset
    have hA (z : ℂ) : z ∈ A ↔ g z ≠ 0 := hf.mem_toFinset
    have hm (z : ℂ) (hz : z ∈ A) : z ∈ nontrivialZerosUpTo T := by
      by_contra he
      exact (hA z).mp hz (by simp [g, Set.indicator, he])
    have hN := count_from_support A (fun z hz => (hA z).mpr hz) hm
    let cut := fun n : ℕ => A.filter (fun z => z.im ≤ (n:ℝ)+3)
    let step := fun n : ℕ => A.filter (fun z => (n:ℝ)+3 < z.im ∧ z.im ≤ (n:ℝ)+1+3)
    have h₃ : (zeroCount 3 : ℝ) = mass (cut 0) := by
      apply count_from_support
      · intro z hz
        change (nontrivialZerosUpTo 3).indicator zetaZeroOrder z ≠ 0 at hz
        have hmem : z ∈ nontrivialZerosUpTo 3 := by
          by_contra he
          exact hz (by simp [Set.indicator, he])
        have hmemT : z ∈ nontrivialZerosUpTo T := ⟨hmem.1, hmem.2.1, by linarith [hmem.2.2]⟩
        have hgz : g z ≠ 0 := by simpa [g, Set.indicator, hmem, hmemT] using hz
        exact Finset.mem_filter.mpr ⟨(hA z).mpr hgz, by simpa using hmem.2.2⟩
      · intro z hz
        obtain ⟨hzA, hle⟩ := Finset.mem_filter.mp (show z ∈ A.filter _ from hz)
        exact ⟨(hm z hzA).1, (hm z hzA).2.1, by simpa using hle⟩
    have hpart (n : ℕ) : mass (cut (n+1)) = mass (cut n) + mass (step n) := by
      simp only [mass, cut, step, Finset.sum_filter, Nat.cast_succ, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z.im ≤ (n:ℝ)+3
      · have hz' : z.im ≤ (n:ℝ)+1+3 := by linarith
        simp [hz, hz', not_lt.mpr hz]
      · simp [hz, lt_of_not_ge hz]
    have hstep (n : ℕ) (hn : (n:ℝ) ≤ T) : mass (step n)*L ≤ B := by
      let t := (n:ℝ)+7/2
      have ht : 3 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsl := weighted_slab ht (step n) (by
        intro z hz
        change z ∈ A.filter (fun z => (n:ℝ)+3 < z.im ∧ z.im ≤ (n:ℝ)+1+3) at hz
        obtain ⟨ha, hl, hr⟩ := Finset.mem_filter.mp hz
        refine ⟨(hm z ha).1, abs_le.mpr ⟨?_, ?_⟩⟩ <;> dsimp [t] <;> linarith)
      have hrat : |t|+6 ≤ 2*T := by rw [abs_of_nonneg (by linarith : 0 ≤ t)]; dsimp [t]; linarith
      have hlog := Real.log_le_log (by positivity) hrat
      rw [Real.log_mul (by norm_num) (by linarith : T ≠ 0)] at hlog
      change (∑ z ∈ step n, (zetaZeroOrder z : ℝ))*Real.log (6/5) ≤
        Real.log 16 + 2*Real.log 2 + 2*Real.log T
      linarith only [hsl, hlog]
    have hi (n : ℕ) (hn : (n:ℝ) ≤ T) :
        mass (cut n)*L ≤ mass (cut 0)*L + (n:ℝ)*B := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ] at hn ⊢
        have h := ih (by linarith)
        rw [hpart, add_mul]
        linarith only [h, hstep n (by linarith)]
    have hc : cut ⌊T⌋₊ = A := by
      ext z
      simp only [cut, Finset.mem_filter, and_iff_left_iff_imp]
      intro hz
      linarith [(hm z hz).2.2, Nat.lt_floor_add_one T]
    have hfin := hi ⌊T⌋₊ (Nat.floor_le (by linarith))
    rw [hc, ← hN, ← h₃] at hfin
    exact hfin.trans (add_le_add_left (mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) hB) _)
  · have hz : zeroCount T = 0 := by
      rw [zeroCount, finsum_mem_def]
      exact finsum_of_not_hasFiniteSupport hf
    change (zeroCount T : ℝ)*L ≤ (zeroCount 3 : ℝ)*L + T*B
    rw [hz, Nat.cast_zero, zero_mul]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hL) (mul_nonneg (by linarith) hB)

theorem eventual_denominator :
    ∀ᶠ T : ℝ in atTop, (zeroCount T : ℝ) ≤ 11*T*Real.log T := by
  let L := Real.log (6/5)
  let C := Real.log 16 + 2*Real.log 2
  let K := (zeroCount 3 : ℝ)*L + C
  have hδ : 0 < 11*L-2 := sub_pos.mpr log_margin
  have hL : 0 < L := Real.log_pos (by norm_num)
  have he := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (K/(11*L-2)))
  filter_upwards [he, eventually_ge_atTop (12 : ℝ)] with T ht hT
  have hK : K ≤ Real.log T * (11*L-2) := (div_le_iff₀ hδ).mp ht
  have ha : 0 ≤ (zeroCount 3 : ℝ)*L := mul_nonneg (Nat.cast_nonneg _) hL.le
  have hlow := mul_le_mul_of_nonneg_left (show 1 ≤ T by linarith) ha
  have hl := mul_le_mul_of_nonneg_left hK (show 0 ≤ T by linarith)
  have hc := count_bound hT
  change (zeroCount T : ℝ)*L ≤ (zeroCount 3 : ℝ)*L + T*(C + 2*Real.log T) at hc
  apply (le_of_mul_le_mul_right ?_ hL : (zeroCount T : ℝ) ≤ 11*T*Real.log T)
  dsimp only [K] at hl
  nlinarith only [hl, hlow, hc]

end
end PeriodFour
```
