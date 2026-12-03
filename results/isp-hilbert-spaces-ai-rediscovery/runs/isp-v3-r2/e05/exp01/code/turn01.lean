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

open scoped BigOperators

theorem fixed_schedule_compact_gap
    {Y V : Type*} [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℂ V]
    {K : Set Y} (hK : IsCompact K) (b : ℕ → V)
    (col : (j : ℕ) → Fin (j + 1) → Y → V)
    (hcol : ∀ j k, Continuous (col j k)) (c : ℝ)
    (h : ∀ J : ℕ, ∃ y ∈ K, ∀ j ≤ J, ∀ z : Fin (j + 1) → ℂ,
      c ≤ ‖b j - ∑ k, z k • col j k y‖) :
    ∃ y ∈ K, ∀ j : ℕ, ∀ z : Fin (j + 1) → ℂ,
      c ≤ ‖b j - ∑ k, z k • col j k y‖ := by
  classical
  let F (j : ℕ) : Set Y := ⋂ z : Fin (j + 1) → ℂ,
    {y : Y | c ≤ ‖b j - ∑ k, z k • col j k y‖}
  have hF (j : ℕ) : IsClosed (F j) := by
    apply isClosed_iInter
    intro z
    apply isClosed_le continuous_const
    fun_prop
  by_contra hn
  have cover : K ⊆ ⋃ j, (F j)ᶜ := by
    intro y hy
    by_contra hout
    apply hn
    refine ⟨y, hy, fun j => ?_⟩
    have hj : y ∈ F j := by
      by_contra hmiss
      exact hout (Set.mem_iUnion.mpr ⟨j, hmiss⟩)
    simpa only [F, Set.mem_iInter, Set.mem_setOf_eq] using hj
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover _ (fun j => (hF j).isOpen_compl) cover
  obtain ⟨y, hy, hall⟩ := h (s.sup id)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hs hy)
  obtain ⟨hjs, hbad⟩ := Set.mem_iUnion.mp hj
  apply hbad
  simpa only [F, Set.mem_iInter, Set.mem_setOf_eq] using
    hall j (Finset.le_sup (f := id) hjs)

#check WeakSpace
#check WeakDual.isCompact_closedBall
#check InnerProductSpace.toDual
#check Submodule.topologicalClosure_minimal
#check ContinuousLinearMap.adjoint_inner_right



end Problem
