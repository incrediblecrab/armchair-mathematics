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

#check Polynomial.induction_on_degree
#check Polynomial.induction_on_mul
#check IsAlgClosed.induction_on_degree
#check Polynomial.exists_root_of_degree_pos
#check IsAlgClosed.exists_root
#check Polynomial.dvd_iff_isRoot
#check Polynomial.natDegree_mul
#check Polynomial.natDegree_X_sub_C
#check Submodule.orthogonal_orthogonal_eq_closure
#check Submodule.orthogonal_orthogonal
#check Submodule.mem_orthogonal'
#check Submodule.mem_orthogonal
#check ContinuousLinearMap.pow_apply
#check ContinuousLinearMap.mul_apply
#check Polynomial.aeval_X
#check Polynomial.aeval_C
#check ContinuousLinearMap.algebraMap_apply
#check ContinuousLinearMap.smulRight
#check tendsto_nhds_unique
#check inner_smul_right
#check inner_smul_left



end Problem
