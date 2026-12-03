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

theorem rational_rectangle_inside_ball {s : ℂ} {r : ℝ}
    (hl : 1 / 2 < s.re) (hu : s.re < 1) (hr : 0 < r) :
    ∃ a b c d : ℚ,
      1 / 2 < (a : ℝ) ∧ (a : ℝ) < s.re ∧ s.re < (b : ℝ) ∧ (b : ℝ) < 1 ∧
      (c : ℝ) < s.im ∧ s.im < (d : ℝ) ∧
      ∀ z : ℂ, (a : ℝ) ≤ z.re → z.re ≤ (b : ℝ) →
        (c : ℝ) ≤ z.im → z.im ≤ (d : ℝ) → dist z s < r := by
  obtain ⟨a, ha, has⟩ := exists_rat_btwn
    (max_lt hl (show s.re - r / 2 < s.re by linarith))
  obtain ⟨b, hsb, hb⟩ := exists_rat_btwn
    (lt_min hu (show s.re < s.re + r / 2 by linarith))
  obtain ⟨c, hc, hcs⟩ := exists_rat_btwn (show s.im - r / 2 < s.im by linarith)
  obtain ⟨d, hsd, hd⟩ := exists_rat_btwn (show s.im < s.im + r / 2 by linarith)
  have ha' := lt_of_le_of_lt (le_max_right _ _) ha
  have hb' := lt_of_lt_of_le hb (min_le_right _ _)
  refine ⟨a, b, c, d, lt_of_le_of_lt (le_max_left _ _) ha, has, hsb,
    lt_of_lt_of_le hb (min_le_left _ _), hcs, hsd, ?_⟩
  intro z haz hzb hcz hzd
  have hx : |z.re - s.re| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hy : |z.im - s.im| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [dist_eq_norm]
  calc
    ‖z - s‖ ≤ |(z - s).re| + |(z - s).im| := Complex.norm_le_abs_re_add_abs_im _
    _ < r := by simpa only [Complex.sub_re, Complex.sub_im, add_halves] using add_lt_add hx hy



end Problem
