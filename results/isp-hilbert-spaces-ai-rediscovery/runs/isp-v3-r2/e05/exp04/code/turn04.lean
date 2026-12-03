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

theorem commuting_coercivity_bound
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (N A : H →L[ℂ] H) (hcomm : Commute A N)
    (hstep : ∀ y : H, ‖y‖ ≤ ‖N y‖ + ‖A y‖)
    (k : ℕ) (hk : ‖N ^ k‖ ≤ 1 / 2) (x : H) :
    ‖x‖ ≤ (2 * ∑ i ∈ Finset.range k, ‖N ^ i‖) * ‖A x‖ := by
  have iter (n : ℕ) :
      ‖x‖ ≤ ‖(N ^ n) x‖ + (∑ i ∈ Finset.range n, ‖N ^ i‖) * ‖A x‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : A ((N ^ n) x) = (N ^ n) (A x) :=
        congrArg (fun L : H →L[ℂ] H => L x) (hcomm.pow_right n).eq
      have hp : N ((N ^ n) x) = (N ^ (n + 1)) x := by rw [pow_succ']; rfl
      have hs := hstep ((N ^ n) x)
      rw [he, hp] at hs
      have hb := (N ^ n).le_opNorm (A x)
      rw [Finset.sum_range_succ, add_mul]
      linarith
  have ht := ((N ^ k).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hk (norm_nonneg x))
  have hi := iter k
  linarith



end Problem
