import Mathlib

namespace Problem

def P : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M


open Filter Topology
open scoped BigOperators

theorem sq_tail_bound_of_finite_sums {H : Type} [NormedAddCommGroup H]
    {v : ℕ → H} {x : H} (hs : HasSum v x) (N : ℕ) (q : ℝ)
    (h : ∀ s : Finset ℕ, (∀ i ∈ s, N ≤ i) → ‖∑ i ∈ s, v i‖ ^ 2 ≤ q) :
    ‖x - ∑ i ∈ Finset.range N, v i‖ ^ 2 ≤ q := by
  have hu : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, v i) atTop (𝓝 x) := hs
  apply le_of_tendsto ((hu.sub_const _).norm.pow 2)
  filter_upwards [eventually_ge_atTop (Finset.range N)] with s hsN
  have heq : (∑ i ∈ s \ Finset.range N, v i) =
      (∑ i ∈ s, v i) - ∑ i ∈ Finset.range N, v i :=
    eq_sub_iff_add_eq.mpr (Finset.sum_sdiff hsN)
  rw [← heq]
  apply h
  intro i hi
  simpa using (Finset.mem_sdiff.mp hi).2

#check Orthonormal.inner_right_sum
#check Orthonormal.inner_left_sum
#check orthonormal_iff_ite
#check norm_sq_eq_re_inner
#check lp.norm_apply_le_norm
#check lp.evalCLM
#check HilbertBasis.repr_apply_apply
#check FiniteDimensional.span_of_finite
#check Finset.tendsto_sum_nat



end Problem
