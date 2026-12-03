import Mathlib

namespace Problem

def P : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M


namespace GramDirection

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem energy (B : K →L[ℂ] H) (ε : ℝ) (e z : H)
    (hz : e = B (ContinuousLinearMap.adjoint B z) + (ε : ℂ) • z) :
    (inner ℂ z e).re = ‖ContinuousLinearMap.adjoint B z‖ ^ 2 + ε * ‖z‖ ^ 2 := by
  rw [hz, inner_add_right, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left B,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  simp [pow_two, Complex.mul_re]

theorem directional_readout (B : K →L[ℂ] H) (ε : ℝ) (hε : 0 ≤ ε) (e z f : H)
    (hz : e = B (ContinuousLinearMap.adjoint B z) + (ε : ℂ) • z) :
    ‖inner ℂ f e‖ ^ 2 ≤
      (‖ContinuousLinearMap.adjoint B f‖ ^ 2 + ε * ‖f‖ ^ 2) * (inner ℂ z e).re := by
  let D := ContinuousLinearMap.adjoint B
  have hnε : ‖(ε : ℂ)‖ = ε := by simp [Real.norm_eq_abs, abs_of_nonneg hε]
  have hi : inner ℂ f e = inner ℂ (D f) (D z) + (ε : ℂ) * inner ℂ f z := by
    rw [hz, inner_add_right, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left B]
  have hbound : ‖inner ℂ f e‖ ≤ ‖D f‖ * ‖D z‖ + ε * (‖f‖ * ‖z‖) := calc
    _ = ‖inner ℂ (D f) (D z) + (ε : ℂ) * inner ℂ f z‖ := congrArg norm hi
    _ ≤ ‖inner ℂ (D f) (D z)‖ + ‖(ε : ℂ) * inner ℂ f z‖ := norm_add_le _ _
    _ = ‖inner ℂ (D f) (D z)‖ + ε * ‖inner ℂ f z‖ := by rw [norm_mul, hnε]
    _ ≤ _ := add_le_add (norm_inner_le_norm _ _)
      (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hε)
  rw [energy B ε e z hz]
  change _ ≤ (‖D f‖ ^ 2 + ε * ‖f‖ ^ 2) * (‖D z‖ ^ 2 + ε * ‖z‖ ^ 2)
  calc
    _ ≤ (‖D f‖ * ‖D z‖ + ε * (‖f‖ * ‖z‖)) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hbound
    _ ≤ _ := by
      nlinarith [mul_nonneg hε (sq_nonneg (‖D f‖ * ‖z‖ - ‖f‖ * ‖D z‖))]

theorem prefix_obstruction {n : ℕ} (B : EuclideanSpace ℂ (Fin n) →L[ℂ] H)
    (ε : ℝ) (hε : 0 < ε) (e z f : H) (hf : ‖f‖ = 1)
    (hz : e = B (ContinuousLinearMap.adjoint B z) + (ε : ℂ) • z)
    (hsmall : (∑ i : Fin n, ‖inner ℂ (B (EuclideanSpace.single i 1)) f‖ ^ 2) ≤ ε) :
    ‖inner ℂ f e‖ ^ 2 / 2 ≤ ε * (inner ℂ z e).re := by
  have hcoord (i : Fin n) : (ContinuousLinearMap.adjoint B f) i =
      inner ℂ (B (EuclideanSpace.single i 1)) f := calc
    _ = inner ℂ (EuclideanSpace.single i 1) (ContinuousLinearMap.adjoint B f) := by
      simp [EuclideanSpace.inner_single_left]
    _ = _ := ContinuousLinearMap.adjoint_inner_right B _ _
  have hs : ‖ContinuousLinearMap.adjoint B f‖ ^ 2 ≤ ε := by
    simpa only [EuclideanSpace.norm_sq_eq, hcoord] using hsmall
  have hcoef : ‖ContinuousLinearMap.adjoint B f‖ ^ 2 + ε * ‖f‖ ^ 2 ≤ 2 * ε := by
    rw [hf]
    linarith
  have hE : 0 ≤ (inner ℂ z e).re := by
    rw [energy B ε e z hz]
    positivity
  have h := (directional_readout B ε hε.le e z f hz).trans (mul_le_mul_of_nonneg_right hcoef hE)
  linarith

end GramDirection



end Problem
