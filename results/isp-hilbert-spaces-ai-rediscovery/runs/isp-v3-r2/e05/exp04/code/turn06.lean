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

theorem fresh_gram_defect_identity
    {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (A : U →L[ℝ] V) (e : V) (t : ℝ) (ht : 0 ≤ t) (v u : U) :
    let F := fun y : U => ‖A y - e‖ ^ 2 + t * ‖y‖ ^ 2
    let g := A.adjoint (A v - e) + t • v
    t * (F u - F v) + ‖g‖ ^ 2 =
      t * ‖A (u - v)‖ ^ 2 + ‖g + t • (u - v)‖ ^ 2 := by
  let w := u - v
  let r := A v - e
  let g := A.adjoint r + t • v
  change t * ((‖A u - e‖ ^ 2 + t * ‖u‖ ^ 2) -
    (‖r‖ ^ 2 + t * ‖v‖ ^ 2)) + ‖g‖ ^ 2 =
      t * ‖A w‖ ^ 2 + ‖g + t • w‖ ^ 2
  have hu : v + w = u := by dsimp [w]; abel
  have hr : r + A w = A u - e := by dsimp [r, w]; rw [map_sub]; abel
  have hadj : ⟪A.adjoint r, w⟫_ℝ = ⟪r, A w⟫_ℝ := by exact?
  have hg : ⟪g, w⟫_ℝ = ⟪r, A w⟫_ℝ + t * ⟪v, w⟫_ℝ := by
    rw [show g = A.adjoint r + t • v from rfl, inner_add_left, hadj,
      real_inner_smul_left]
  have he : ‖A u - e‖ ^ 2 = ‖r‖ ^ 2 + 2 * ⟪r, A w⟫_ℝ + ‖A w‖ ^ 2 := by
    rw [← hr, norm_add_sq_real]
  have hx : ‖u‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, w⟫_ℝ + ‖w‖ ^ 2 := by
    rw [← hu, norm_add_sq_real]
  rw [he, hx, norm_add_sq_real g (t • w), real_inner_smul_right, hg,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  ring



end Problem
