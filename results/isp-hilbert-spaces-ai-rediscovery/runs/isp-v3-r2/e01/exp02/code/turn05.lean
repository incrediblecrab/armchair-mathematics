import Mathlib

namespace Problem

def P : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M


open scoped BigOperators

theorem finite_basis_energy {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ℕ ℂ H) (a : ℕ → ℂ) (s : Finset ℕ) :
    ‖∑ i ∈ s, a i • b i‖ ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 := by
  classical
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
  change (∑ i ∈ s, inner ℂ (a i • b i) (∑ j ∈ s, a j • b j)).re = _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he : inner ℂ (a i • b i) (∑ j ∈ s, a j • b j) =
      inner ℂ (a i • b i) (a i • b i) := by
    simp [inner_smul_left, b.orthonormal.inner_right_sum a hi, inner_smul_right,
      (orthonormal_iff_ite.mp b.orthonormal) i i]
  rw [he, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), norm_smul,
    b.orthonormal.norm_eq_one i, mul_one]

theorem weighted_finite_tail_sq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ℕ ℂ H) (a : ℕ → ℂ) {w : ℕ → ℝ} (hw : Monotone w)
    {C : ℝ} (ha : ∀ s : Finset ℕ, ∑ i ∈ s, w i * ‖a i‖ ^ 2 ≤ C)
    (N : ℕ) (hN : 0 < w N) (s : Finset ℕ) (hs : ∀ i ∈ s, N ≤ i) :
    ‖∑ i ∈ s, a i • b i‖ ^ 2 ≤ C / w N := by
  apply (le_div_iff₀ hN).mpr
  rw [finite_basis_energy, Finset.sum_mul]
  refine (Finset.sum_le_sum fun i hi => ?_).trans (ha s)
  rw [mul_comm (‖a i‖ ^ 2)]
  exact mul_le_mul_of_nonneg_right (hw (hs i hi)) (sq_nonneg _)

theorem weighted_unit_closed {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ℕ ℂ H) (w : ℕ → ℝ) (C : ℝ) :
    IsClosed {x : H | ‖x‖ = 1 ∧ ∀ s : Finset ℕ,
      ∑ i ∈ s, w i * ‖(b.repr x) i‖ ^ 2 ≤ C} := by
  have heq : {x : H | ‖x‖ = 1 ∧ ∀ s : Finset ℕ,
      ∑ i ∈ s, w i * ‖(b.repr x) i‖ ^ 2 ≤ C} =
      {x : H | ‖x‖ = 1} ∩ ⋂ s : Finset ℕ,
        {x : H | ∑ i ∈ s, w i * ‖(b.repr x) i‖ ^ 2 ≤ C} := by
    ext x
    simp
  rw [heq]
  refine (isClosed_eq continuous_norm continuous_const).inter (isClosed_iInter fun s => ?_)
  apply isClosed_le _ continuous_const
  simp_rw [HilbertBasis.repr_apply_apply]
  fun_prop



end Problem
