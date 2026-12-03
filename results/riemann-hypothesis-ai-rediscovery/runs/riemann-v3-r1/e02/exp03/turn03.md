```lean
open Set Filter
open scoped Topology

theorem counterexample_in_right_strip :
    ¬ P ↔ ∃ s : ℂ, 1 / 2 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 := by
  classical
  rw [P_iff_right_half_strip]
  push Not
  rfl

theorem zeta_punctured_nonzero_left {s : ℂ} (hs : s.re < 1) :
    ∀ᶠ z in 𝓝[≠] s, riemannZeta z ≠ 0 := by
  let U : Set ℂ := {z | z.re < 1}
  have hopen : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hconv : Convex ℝ U := by
    apply convex_halfSpace_lt (f := Complex.re)
    constructor <;> intros <;> simp
  have hd : DifferentiableOn ℂ riemannZeta U := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_riemannZeta
    rintro rfl
    simpa [U] using hz
  have ha := hd.analyticOnNhd hopen
  rcases (ha s hs).eventually_eq_zero_or_eventually_ne_zero with he | hn
  · have hall : EqOn riemannZeta (fun _ : ℂ => (0 : ℂ)) U :=
      ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        hconv.isPreconnected (show s ∈ U from hs) he
    have hzero := hall (show (0 : ℂ) ∈ U by norm_num [U])
    norm_num [riemannZeta_zero] at hzero
  · exact hn

theorem zeta_isolating_radius {s : ℂ} (hs : s.re < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, dist z s < r → z ≠ s → riemannZeta z ≠ 0 := by
  exact Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (zeta_punctured_nonzero_left hs))
```
