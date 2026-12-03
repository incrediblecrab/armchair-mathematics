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

theorem zeta_zero_of_boundary_gap {U : Set ℂ} (hU : Bornology.IsBounded U)
    (hpole : (1 : ℂ) ∉ closure U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) {b : ℝ}
    (hc : ‖riemannZeta z₀‖ < b)
    (hb : ∀ w ∈ frontier U, b ≤ ‖riemannZeta w‖) :
    ∃ z ∈ U, riemannZeta z = 0 := by
  by_contra! hno
  have hbpos : 0 < b := lt_of_le_of_lt (norm_nonneg _) hc
  have hn : ∀ w ∈ closure U, riemannZeta w ≠ 0 := by
    intro w hw
    by_cases hwU : w ∈ U
    · exact hno w hwU
    · have hwf : w ∈ frontier U := ⟨hw, fun hi => hwU (interior_subset hi)⟩
      intro hw0
      have h := hb w hwf
      rw [hw0, norm_zero] at h
      exact (not_le_of_gt hbpos) h
  have hf : DifferentiableOn ℂ riemannZeta (closure U) := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_riemannZeta
    rintro rfl
    exact hpole hw
  have hi := hf.inv hn
  have hd : DiffContOnCl ℂ (riemannZeta⁻¹) U :=
    ⟨hi.mono subset_closure, hi.continuousOn⟩
  have hinv : ∀ w ∈ frontier U, ‖(riemannZeta⁻¹) w‖ ≤ b⁻¹ := by
    intro w hw
    change ‖(riemannZeta w)⁻¹‖ ≤ b⁻¹
    rw [norm_inv]
    exact (inv_le_inv₀ (lt_of_lt_of_le hbpos (hb w hw)) hbpos).2 (hb w hw)
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hU hd hinv
    (subset_closure hz₀)
  change ‖(riemannZeta z₀)⁻¹‖ ≤ b⁻¹ at hle
  rw [norm_inv] at hle
  exact (not_le_of_gt hc)
    ((inv_le_inv₀ (norm_pos_iff.mpr (hn z₀ (subset_closure hz₀))) hbpos).1 hle)

theorem notP_of_boundary_gap {U : Set ℂ} (hU : Bornology.IsBounded U)
    (hstrip : ∀ w ∈ closure U, 1 / 2 < w.re ∧ w.re < 1)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) {b : ℝ} (hc : ‖riemannZeta z₀‖ < b)
    (hb : ∀ w ∈ frontier U, b ≤ ‖riemannZeta w‖) : ¬ P := by
  have hpole : (1 : ℂ) ∉ closure U := by
    intro h
    simpa using (hstrip 1 h).2
  obtain ⟨z, hz, hzeta⟩ := zeta_zero_of_boundary_gap hU hpole hz₀ hc hb
  obtain ⟨hl, hu⟩ := hstrip z (subset_closure hz)
  exact fun hP => P_iff_right_half_strip.mp hP z hl hu hzeta



end Problem
