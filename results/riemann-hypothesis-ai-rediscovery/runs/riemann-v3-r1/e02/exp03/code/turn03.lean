import Mathlib

namespace Problem

def P : Prop := RiemannHypothesis


-- from e01/library/l00
theorem reflect_nontrivial_zero {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) (h1 : s ≠ 1) :
    riemannZeta (1 - s) = 0 := by
  have hs : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hz
  have hg : s.Gammaℝ ≠ 0 := by
    intro hg0
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hg0
    cases n with
    | zero => exact hs (by simpa using hn)
    | succ k => exact hnt ⟨k, by simpa [Nat.cast_succ, neg_mul] using hn⟩
  rw [riemannZeta_def_of_ne_zero hs] at hz
  have hc : completedRiemannZeta s = 0 :=
    (div_eq_zero_iff.mp hz).resolve_right hg
  rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr (Ne.symm h1)),
    completedRiemannZeta_one_sub, hc, zero_div]

-- from e01/library/l01
theorem P_iff_right_half_strip :
    P ↔ ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  constructor
  · intro h s hhalf htop hz
    have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      norm_num [Complex.mul_re, Complex.add_re] at hhalf <;>
        linarith [show (0 : ℝ) ≤ n by positivity]
    have h1 : s ≠ 1 := by
      rintro rfl
      simpa using htop
    exact (ne_of_gt hhalf) (h s hz hnt h1)
  · intro h s hz hnt h1
    have upper : ∀ z : ℂ, riemannZeta z = 0 → z.re ≤ 1 / 2 := by
      intro z hzero
      apply le_of_not_gt
      intro hright
      have htop : z.re < 1 :=
        lt_of_not_ge (fun hge => riemannZeta_ne_zero_of_one_le_re hge hzero)
      exact h z hright htop hzero
    have href := upper (1 - s) (reflect_nontrivial_zero hz hnt h1)
    rw [Complex.sub_re, Complex.one_re] at href
    linarith [upper s hz]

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



end Problem
