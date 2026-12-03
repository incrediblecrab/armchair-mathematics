import Mathlib

namespace Problem

def P : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M


-- from e01/library/l00
open Filter Topology

theorem compact_polynomial_gap {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (e : H) (S : Set H) (hS : IsCompact S) (c : ℝ)
    (h : ∀ n : ℕ, ∃ x ∈ S, ∀ p : Polynomial ℂ, p.natDegree ≤ n →
      c ≤ ‖e - (Polynomial.aeval T p) x‖) :
    ∃ x ∈ S, ∀ p : Polynomial ℂ, c ≤ ‖e - (Polynomial.aeval T p) x‖ := by
  choose v hv hgap using h
  obtain ⟨x, hx, φ, hφ, hlim⟩ := hS.tendsto_subseq hv
  refine ⟨x, hx, fun p => ?_⟩
  have hc : IsClosed {z : H | c ≤ ‖e - (Polynomial.aeval T p) z‖} :=
    isClosed_le continuous_const (continuous_const.sub (Polynomial.aeval T p).continuous).norm
  apply hc.mem_of_tendsto hlim
  filter_upwards [eventually_ge_atTop p.natDegree] with k hk
  exact hgap (φ k) p (hk.trans (hφ.id_le k))

open scoped InnerProductSpace

theorem scalar_dominates_numerical_tail {H ι : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : Finset ι) (z : ℂ) (d : ι → ℂ) (b : ι → ℝ) (v : ι → H) (x : H)
    (hv : ∀ i ∈ s, ‖⟪x, v i⟫_ℂ‖ ≤ b i * ‖x‖ ^ 2) :
    (‖z‖ - ∑ i ∈ s, ‖d i‖ * b i) * ‖x‖ ≤
      ‖z • x + ∑ i ∈ s, d i • v i‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let t := ∑ i ∈ s, d i • v i
  have ht : ‖⟪x, t⟫_ℂ‖ ≤ (∑ i ∈ s, ‖d i‖ * b i) * ‖x‖ ^ 2 := by
    dsimp [t]
    rw [inner_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    rw [inner_smul_right, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv i hi) (norm_nonneg _)
  have he : ⟪x, z • x⟫_ℂ = ⟪x, z • x + t⟫_ℂ - ⟪x, t⟫_ℂ := by
    rw [inner_add_right, add_sub_cancel_right]
  have hself : ‖⟪x, z • x⟫_ℂ‖ = ‖z‖ * ‖x‖ ^ 2 := by
    rw [inner_smul_right, norm_mul, inner_self_eq_norm_sq_to_K]
    simp
  have hcs : ‖⟪x, z • x + t⟫_ℂ‖ ≤ ‖x‖ * ‖z • x + t‖ := by
    exact?
  have h := norm_sub_le ⟪x, z • x + t⟫_ℂ ⟪x, t⟫_ℂ
  rw [← he, hself] at h
  change _ ≤ ‖z • x + t‖
  apply le_of_mul_le_mul_right (a := ‖x‖) _ hpos
  nlinarith only [h, ht, hcs]



end Problem
