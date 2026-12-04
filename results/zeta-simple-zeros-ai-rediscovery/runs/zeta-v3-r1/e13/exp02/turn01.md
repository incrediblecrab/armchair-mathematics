```lean
namespace SignedCurvature

open Set MeasureTheory Filter
open scoped Topology

noncomputable section

def squash (λ₀ v : ℝ) : ℝ := v / Real.sqrt (λ₀^2 + v^2)

theorem abs_squash_le_one {λ₀ : ℝ} (hλ : 0 < λ₀) (v : ℝ) :
    |squash λ₀ v| ≤ 1 := by
  have hr : 0 < Real.sqrt (λ₀^2 + v^2) := Real.sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hλ) (sq_nonneg v))
  rw [squash, abs_div, abs_of_pos hr, div_le_one hr, ← Real.sqrt_sq_eq_abs v]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg λ₀))

theorem signed_piece {a b s : ℝ} (hab : a ≤ b) {F W D : ℝ → ℝ}
    (hs : ∀ x ∈ Ioo a b, Real.sign (F x) = s)
    (hW : ∀ x, HasDerivAt W (D x) x) (hD : Continuous D) :
    (∫ x in a..b, Real.sign (F x) * D x) = s * (W b - W a) := by
  calc
    _ = ∫ x in a..b, s * D x := by
      simp only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo (fun x hx => by rw [hs x hx])
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hW x)
          (hD.intervalIntegrable a b)]

theorem telescope (s w : ℕ → ℝ) (n : ℕ) :
    -(∑ i ∈ Finset.range (n+1), s i * (w (i+1) - w i)) =
      s 0 * w 0 - s n * w (n+1) +
        ∑ i ∈ Finset.range n, (s (i+1) - s i) * w (i+1) := by
  induction n with
  | zero => simp <;> ring
  | succ n ih =>
    simp only [Finset.sum_range_succ] at ih ⊢
    linear_combination ih

#check intervalIntegral.sum_integral_adjacent_intervals
#check intervalIntegral.integral_add_adjacent_intervals
#check hasDerivAt_iff_tendsto_slope
#check differentiableAt_riemannZeta
#check AnalyticAt.analyticOrderAt_eq_natCast
#check MeromorphicOn.divisor_apply

end
end SignedCurvature
```
