```lean
open MeasureTheory Set Filter
open scoped Interval

namespace GaussianFlux

theorem period_budget {E D F : ℝ → ℝ} {ν T : ℝ}
    (hD : Continuous D) (hF : Continuous F)
    (hb : ∀ t, HasDerivAt E (F t - (E t + ν * D t)) t)
    (hp : Function.Periodic E T) (a : ℝ) :
    (∫ t in a..a+T, F t) = ∫ t in a..a+T, E t + ν * D t := by
  have hc : Continuous E := continuous_iff_continuousAt.mpr fun t => (hb t).continuousAt
  have hg : Continuous (fun t => E t + ν * D t) := hc.add (continuous_const.mul hD)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := a+T) (fun t _ => hb t) ((hF.sub hg).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    hp a, sub_self] at hi
  exact sub_eq_zero.mp hi

theorem positive_period_mean {E D F : ℝ → ℝ} {ν T : ℝ} (hT : 0 < T)
    (hν : 0 ≤ ν) (hn : ∀ t, 0 ≤ E t) (hd : ∀ t, 0 ≤ D t)
    (hD : Continuous D) (hF : Continuous F)
    (hb : ∀ t, HasDerivAt E (F t - (E t + ν * D t)) t)
    (hp : Function.Periodic E T) (hq : Function.Periodic F T)
    (hne : ∃ t, 0 < E t) (a : ℝ) :
    0 < (∫ t in a..a+T, F t) / T := by
  obtain ⟨b, hbpos⟩ := hne
  apply div_pos _ hT
  rw [hq.intervalIntegral_add_eq a b, period_budget hD hF hb hp b]
  have hc : Continuous E := continuous_iff_continuousAt.mpr fun t => (hb t).continuousAt
  apply intervalIntegral.integral_pos (by linarith)
    ((hc.add (continuous_const.mul hD)).continuousOn)
  · exact fun t _ => add_nonneg (hn t) (mul_nonneg hν (hd t))
  · exact ⟨b, ⟨le_rfl, by linarith⟩, add_pos_of_pos_of_nonneg hbpos (mul_nonneg hν (hd b))⟩

theorem ancient_zero_of_nonpositive_flux {E D F : ℝ → ℝ} {ν M : ℝ}
    (hν : 0 ≤ ν) (hn : ∀ t, 0 ≤ E t) (hd : ∀ t, 0 ≤ D t)
    (hf : ∀ t, F t ≤ 0) (hM : ∀ t, E t ≤ M)
    (hb : ∀ t, HasDerivAt E (F t - (E t + ν * D t)) t) :
    ∀ t, E t = 0 := by
  have hprod (t : ℝ) := (Real.hasDerivAt_exp t).fun_mul (hb t)
  have hanti : Antitone (fun t => Real.exp t * E t) := by
    apply antitone_of_deriv_nonpos (fun t => (hprod t).differentiableAt)
    intro t
    rw [(hprod t).deriv]
    calc
      _ = Real.exp t * (F t - ν * D t) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le
        (sub_nonpos.mpr ((hf t).trans (mul_nonneg hν (hd t))))
  have hlim : Tendsto (fun s : ℝ => Real.exp s * M) atBot (nhds 0) := by
    simpa using Real.tendsto_exp_atBot.mul_const M
  intro t
  have hle : Real.exp t * E t ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_le_atBot t] with s hs
    exact (hanti hs).trans (mul_le_mul_of_nonneg_left (hM s) (Real.exp_pos s).le)
  apply le_antisymm _ (hn t)
  by_contra! h
  exact (not_lt_of_ge hle) (mul_pos (Real.exp_pos t) h)

end GaussianFlux
```
