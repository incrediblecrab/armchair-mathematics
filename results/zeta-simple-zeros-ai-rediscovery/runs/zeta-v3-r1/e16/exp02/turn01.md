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
  simpa [Function.comp_def] using hf.comp x ((hasDerivAt_id x).add_const 1)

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

theorem strip_block_bound {s : ℂ} (hs : -(1/2 : ℝ) ≤ s.re) (k : ℕ) :
    ‖block s (4 * (k : ℝ) + 1)‖ ≤
      ‖s‖ * ‖s + 1‖ * (4 * (k : ℝ) + 1) ^ (-(3/2) : ℝ) := by
  apply (block_bound (by positivity) (by linarith : -2 ≤ s.re)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    (by linarith)

end
end PeriodFour
```
