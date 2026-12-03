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

open scoped unitInterval

theorem homotopic_of_boundary_error {X : Type*} [TopologicalSpace X]
    (p q : C(X, {z : ℂ // z ≠ 0}))
    (herr : ∀ x, ‖(q x : ℂ) - (p x : ℂ)‖ < ‖(p x : ℂ)‖) :
    p.Homotopic q := by
  let f (tx : I × X) : ℂ :=
    (p tx.2 : ℂ) + (tx.1 : ℝ) • ((q tx.2 : ℂ) - (p tx.2 : ℂ))
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hn (tx : I × X) : f tx ≠ 0 := by
    intro hz
    have he : (tx.1 : ℝ) • ((q tx.2 : ℂ) - (p tx.2 : ℂ)) = -(p tx.2 : ℂ) := by
      simpa [f] using congrArg (fun z : ℂ => z - (p tx.2 : ℂ)) hz
    have hlt : ‖(tx.1 : ℝ) • ((q tx.2 : ℂ) - (p tx.2 : ℂ))‖ < ‖(p tx.2 : ℂ)‖ := calc
      _ = (tx.1 : ℝ) * ‖(q tx.2 : ℂ) - (p tx.2 : ℂ)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg tx.1.property.1]
      _ ≤ 1 * ‖(q tx.2 : ℂ) - (p tx.2 : ℂ)‖ :=
        mul_le_mul_of_nonneg_right tx.1.property.2 (norm_nonneg _)
      _ < _ := by simpa using herr tx.2
    rw [he, norm_neg] at hlt
    exact (lt_irrefl _ hlt)
  refine ⟨{ toFun := fun tx => ⟨f tx, hn tx⟩
            continuous_toFun := hf.subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    simp [f]
  · intro x
    apply Subtype.ext
    simp [f]

#check ContinuousMap.Homotopic.trans
#check ContinuousMap.const
#check Complex.smul_re
#check ContinuousOn.comp_continuous
#check Convex.combo_self
#check Convex.add_smul_mem



end Problem
