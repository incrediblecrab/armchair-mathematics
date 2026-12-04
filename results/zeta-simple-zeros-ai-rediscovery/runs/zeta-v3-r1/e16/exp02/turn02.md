```lean
namespace PeriodFour

open Set MeasureTheory

noncomputable section

def F (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (-s)
def D (s : ℂ) (x : ℝ) : ℂ := (-s) * (x : ℂ) ^ (-s - 1)
def DD (s : ℂ) (x : ℝ) : ℂ :=
  (-s) * ((-s - 1) * (x : ℂ) ^ ((-s - 1) - 1))
def block (s : ℂ) (a : ℝ) : ℂ :=
  F s a - 2 * F s (a + 1) + F s (a + 2)

private theorem power_slope (p : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ p) (p * (x : ℂ) ^ (p - 1)) x := by
  by_cases hp : p = 0
  · subst p
    simpa using (hasDerivAt_const x (1 : ℂ))
  · exact hasDerivAt_ofReal_cpow_const hx.ne' hp

theorem F_slope (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (F s) (D s x) x := power_slope (-s) hx

theorem D_slope (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (D s) (DD s x) x :=
  (power_slope (-s - 1) hx).const_mul (-s)

private theorem shift_slope {f : ℝ → ℂ} {x : ℝ} {d : ℂ}
    (hf : HasDerivAt f d (x + 1)) :
    HasDerivAt (fun y : ℝ => f (y + 1)) d x := by
  have hi : HasDerivAt (fun y : ℝ => y + 1) 1 x := (hasDerivAt_id x).add_const 1
  first
  | simpa [Function.comp_def] using hf.scomp x hi
  | simpa [Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt x hi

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
  have hs : Summable (fun k : ℕ => W k) := by
    first | exact summable_of_sum_range_le hn hb | exact?
  exact ⟨hs, le_of_tendsto hs.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hb)⟩

def G (s : ℂ) : ℂ := ∑' k : ℕ, block s (4 * (k : ℝ) + 1)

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

def center (n : ℝ) : ℂ := 2 + (n : ℂ) * Complex.I

theorem outer_disk_bound {n : ℝ} {s : ℂ} (hs : s ∈ Metric.closedBall (center n) (5/2)) :
    ‖G s‖ ≤ (3/2) * (|n|+6)^2 := by
  have hd : ‖s - center n‖ ≤ 5/2 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hs
  have hr := (abs_le.mp ((Complex.abs_re_le_norm (s - center n)).trans hd)).1
  have hc : (center n).re = 2 := by simp [center]
  rw [Complex.sub_re, hc] at hr
  have hstrip : -(1/2 : ℝ) ≤ s.re := by linarith
  have hcN : ‖center n‖ ≤ 2 + |n| := by
    simpa [center, norm_mul, Real.norm_eq_abs] using norm_add_le (2 : ℂ) ((n : ℂ)*Complex.I)
  have hN : ‖s‖ ≤ |n|+9/2 := by
    have ht : ‖s‖ ≤ ‖s-center n‖+‖center n‖ := by
      simpa using norm_add_le (s-center n) (center n)
    linarith
  have hN' : ‖s+1‖ ≤ |n|+11/2 := by
    have ht : ‖s+1‖ ≤ ‖s‖+1 := by simpa using norm_add_le s 1
    linarith
  have hp : ‖s‖ * ‖s+1‖ ≤ (|n|+6)^2 := by
    rw [pow_two]
    exact mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by positivity)
  linarith only [(series_bound hstrip).2, hp]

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

end
end PeriodFour
```
