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

open Set

-- A scalar test for the same rectangle enclosures: if ζ has no zero,
-- its reciprocal cannot be larger inside than everywhere on the boundary.
example {U : Set ℂ} (hU : Bornology.IsBounded U) (ho : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hc : ContinuousOn f (closure U)) {B : ℝ}
    (hb : ∀ w ∈ frontier U, ‖f w‖ ≤ B) {z : ℂ} (hz : z ∈ closure U) :
    ‖f z‖ ≤ B := by
  exact?

#check Complex.norm_le_of_forall_mem_frontier_norm_le
#check Complex.norm_leOn_closure_of_isBounded_of_continuousOn_of_differentiableOn
#check Complex.exists_mem_frontier_isMaxOn_norm
#check Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
#check DifferentiableOn.inv
#check ContinuousOn.inv₀
#check inv_le_inv₀
#check Complex.norm_inv
#check norm_inv
#check IsCompact.exists_isMinOn



end Problem
