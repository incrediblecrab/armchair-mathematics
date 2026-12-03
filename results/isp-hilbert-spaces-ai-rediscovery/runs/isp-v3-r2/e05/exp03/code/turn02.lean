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

open Filter Topology

theorem dyadic_no_scalar_limit (n : ℕ → ℕ) (s d : ℕ → ℂ)
    (hn : ∀ k, n (k + 1) = n k + n k)
    (hs : ∀ k, s k ^ 2 = d k * s (k + 1))
    (hd : Tendsto d atTop (𝓝 0)) (a : ℂ) :
    ¬ Tendsto (fun k => s k * a ^ n k) atTop (𝓝 1) := by
  intro h
  have hnext : Tendsto (fun k => s (k + 1) * a ^ n (k + 1)) atTop (𝓝 1) :=
    h.comp (tendsto_atTop_mono (fun k : ℕ => Nat.le_succ k) tendsto_id)
  have heq : (fun k => (s k * a ^ n k) ^ 2) =
      fun k => d k * (s (k + 1) * a ^ n (k + 1)) := by
    funext k
    rw [mul_pow, hs k, hn k, pow_add, pow_two]
    ring
  have h0 : Tendsto (fun k => (s k * a ^ n k) ^ 2) atTop (𝓝 0) := by
    rw [heq]
    simpa using hd.mul hnext
  have h1 : Tendsto (fun k => (s k * a ^ n k) ^ 2) atTop (𝓝 1) := by
    simpa using h.pow 2
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

theorem powers_mod_invariant {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (M : Submodule ℂ H) (hM : ∀ x ∈ M, T x ∈ M)
    (a : ℂ) (x : H) (hx : T x - a • x ∈ M) (n : ℕ) :
    (T ^ n) x - a ^ n • x ∈ M := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := M.add_mem (hM _ ih) (M.smul_mem (a ^ n) hx)
    rw [map_sub, map_smul, smul_sub, smul_smul, sub_add_sub_cancel] at h
    simpa only [pow_succ' T, ContinuousLinearMap.mul_apply, pow_succ a] using h

#check Submodule.topologicalClosure_eq
#check Submodule.topologicalClosure_minimal
#check Polynomial.eq_C_of_natDegree_eq_zero
#check Polynomial.degree_eq_natDegree
#check Polynomial.X_sub_C_ne_zero
#check inner_sub_right
#check tendsto_const_nhds



end Problem
