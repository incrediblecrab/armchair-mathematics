import Mathlib

namespace Problem

def P : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M


section GramCost

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem gram_resolvent_cost (B : K →L[ℂ] H) (ε : ℝ) (hε : 0 ≤ ε) (e z : H)
    (hz : e = B (ContinuousLinearMap.adjoint B z) + (ε : ℂ) • z) (h : K) :
    ‖e - B (ContinuousLinearMap.adjoint B z + h)‖ ^ 2 +
        ε * ‖ContinuousLinearMap.adjoint B z + h‖ ^ 2 =
      ε * (inner ℂ z e).re + ‖B h‖ ^ 2 + ε * ‖h‖ ^ 2 := by
  let b := ContinuousLinearMap.adjoint B z
  change ‖e - B (b + h)‖ ^ 2 + ε * ‖b + h‖ ^ 2 =
    ε * (inner ℂ z e).re + ‖B h‖ ^ 2 + ε * ‖h‖ ^ 2
  have hz' : e = B b + (ε : ℂ) • z := hz
  have hzb (k : K) : inner ℂ z (B k) = inner ℂ b k :=
    (ContinuousLinearMap.adjoint_inner_left B k z).symm
  have hres : e - B (b + h) = (ε : ℂ) • z - B h := by
    rw [hz', map_add]
    abel
  rw [hres, norm_sub_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), hz',
    inner_add_right, inner_smul_right, inner_smul_left, hzb h, hzb b,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_smul]
  simp [Complex.mul_re, Real.norm_eq_abs, abs_of_nonneg hε] <;> ring

theorem gram_resolvent_sandwich (B : K →L[ℂ] H) (ε : ℝ) (hε : 0 ≤ ε) (e z : H)
    (hz : e = B (ContinuousLinearMap.adjoint B z) + (ε : ℂ) • z) (a : K) :
    ‖e - B (ContinuousLinearMap.adjoint B z)‖ ^ 2 ≤ ε * (inner ℂ z e).re ∧
      ε * (inner ℂ z e).re ≤ ‖e - B a‖ ^ 2 + ε * ‖a‖ ^ 2 := by
  let b := ContinuousLinearMap.adjoint B z
  have h0 := gram_resolvent_cost B ε hε e z hz (0 : K)
  have ha := gram_resolvent_cost B ε hε e z hz (a - b)
  change ‖e - B (b + (a - b))‖ ^ 2 + ε * ‖b + (a - b)‖ ^ 2 =
    ε * (inner ℂ z e).re + ‖B (a - b)‖ ^ 2 + ε * ‖a - b‖ ^ 2 at ha
  rw [show b + (a - b) = a by abel] at ha
  simp at h0
  constructor
  · linarith [mul_nonneg hε (sq_nonneg ‖ContinuousLinearMap.adjoint B z‖)]
  · linarith [sq_nonneg ‖B (a - b)‖, mul_nonneg hε (sq_nonneg ‖a - b‖)]

end GramCost



end Problem
