```lean
open MeasureTheory Set Filter Metric
open scoped Topology

theorem spline_vertical_average_analytic (g : ℂ → ℂ) (W : ℝ → ℂ)
    (hg : AnalyticOnNhd ℂ g {z : ℂ | 1/2 < z.re}) (hW : Continuous W)
    (hdom : ∀ c : ℂ, 1/2 < c.re → ∃ r : ℝ, 0 < r ∧
      closedBall c (2*r) ⊆ {z : ℂ | 1/2 < z.re} ∧
      ∃ m : ℝ → ℝ, Integrable m ∧ ∀ z ∈ closedBall c (2*r), ∀ t : ℝ,
        ‖g (z + (t : ℂ) * Complex.I) * W t‖ ≤ m t) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∫ t : ℝ, g (z + (t : ℂ) * Complex.I) * W t)
      {z : ℂ | 1/2 < z.re} := by
  let U : Set ℂ := {z | 1/2 < z.re}
  let T (t : ℝ) := (t : ℂ) * Complex.I
  let F (z : ℂ) (t : ℝ) := g (z + T t) * W t
  let D (z : ℂ) (t : ℝ) := deriv g (z + T t) * W t
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hT : Continuous T := by dsimp [T]; fun_prop
  have shift {z : ℂ} (hz : z ∈ U) (t : ℝ) : z + T t ∈ U := by
    change 1/2 < (z + (t : ℂ) * Complex.I).re
    simpa [Complex.add_re, Complex.mul_re] using (show 1/2 < z.re from hz)
  have diff (z : ℂ) (hz : z ∈ U) (t : ℝ) :
      HasDerivAt (fun w => F w t) (D z t) z := by
    have h := (hg _ (shift hz t)).differentiableAt.hasDerivAt
    simpa [F, D, Function.comp_def] using
      ((h.comp z ((hasDerivAt_id z).add_const (T t))).mul_const (W t))
  have meas (q : ℂ → ℂ) (hq : ∀ w ∈ U, ContinuousAt q w) (z : ℂ) (hz : z ∈ U) :
      AEStronglyMeasurable (fun t : ℝ => q (z + T t) * W t) volume := by
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul _ hW
    apply continuous_iff_continuousAt.mpr
    intro t
    have hh : Continuous (fun u : ℝ => z + T u) := continuous_const.add hT
    exact (hq _ (shift hz t)).comp hh.continuousAt
  have mF (z : ℂ) (hz : z ∈ U) : AEStronglyMeasurable (F z) volume :=
    meas g (fun w hw => (hg w hw).continuousAt) z hz
  change AnalyticOnNhd ℂ (fun z => ∫ t : ℝ, F z t) U
  apply DifferentiableOn.analyticOnNhd _ ho
  intro c hc
  obtain ⟨r, hr, hin, m, hm, hb⟩ := hdom c hc
  have sub (x : ℂ) (hx : x ∈ ball c r) (w : ℂ) (hw : w ∈ closedBall x r) :
      w ∈ closedBall c (2*r) := by
    apply mem_closedBall.mpr
    linarith [dist_triangle w x c, mem_ball.mp hx, mem_closedBall.mp hw]
  have small (x : ℂ) (hx : x ∈ ball c r) : x ∈ U :=
    hin (sub x hx x (mem_closedBall_self hr.le))
  have bound (t : ℝ) (x : ℂ) (hx : x ∈ ball c r) : ‖D x t‖ ≤ m t / r := by
    let f (w : ℂ) := F w t
    have hd (w : ℂ) (hw : w ∈ closedBall x r) : DifferentiableAt ℂ f w :=
      (diff w (hin (sub x hx w hw)) t).differentiableAt
    have hcl : DiffContOnCl ℂ f (ball x r) :=
      ⟨fun w hw => (hd w (ball_subset_closedBall hw)).differentiableWithinAt,
       fun w hw => (hd w ((closure_minimal ball_subset_closedBall isClosed_closedBall)
         hw)).continuousAt.continuousWithinAt⟩
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 hr hcl
      (fun w hw => hb w (sub x hx w (mem_closedBall.mpr (mem_sphere.mp hw).le)) t)
    have heq : deriv f x = D x t := (diff x (small x hx) t).deriv
    simpa [iteratedDeriv_one, heq] using h
  have hFc : Integrable (F c) := hm.mono' (mF c hc) (Eventually.of_forall
    (hb c (mem_closedBall_self (by linarith))))
  have hFm : ∀ᶠ z in 𝓝 c, AEStronglyMeasurable (F z) volume := by
    filter_upwards [ho.mem_nhds hc] with z hz
    exact mF z hz
  have hDm : AEStronglyMeasurable (D c) volume :=
    meas (deriv g) (fun w hw => (hg w hw).deriv.continuousAt) c hc
  have hmi : Integrable (fun t => m t / r) := by
    simpa only [div_eq_mul_inv, mul_comm] using hm.const_mul r⁻¹
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (ball_mem_nhds c hr) hFm hFc hDm (Eventually.of_forall bound) hmi
    (Eventually.of_forall (fun t x hx => diff x (small x hx) t))
  exact H.2.differentiableAt.differentiableWithinAt

theorem spline_average_continue_to_three_quarters (A H : ℂ → ℂ)
    (hA : AnalyticOnNhd ℂ A {z : ℂ | 1/2 < z.re})
    (hH : AnalyticOnNhd ℂ H {z : ℂ | 1/2 < z.re})
    (hseed : A =ᶠ[𝓝 (2 : ℂ)] H) : A (3/4) = H (3/4) := by
  let U : Set ℂ := {z | 1/2 < z.re}
  have hc : Convex ℝ U := by
    apply convex_halfSpace_gt (f := Complex.re)
    constructor <;> intros <;> simp
  exact hA.eqOn_of_preconnected_of_eventuallyEq hH hc.isPreconnected
    (show (2 : ℂ) ∈ U by norm_num [U]) hseed
    (show (3/4 : ℂ) ∈ U by norm_num [U, Complex.div_re, Complex.normSq_apply])
```
