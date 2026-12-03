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

theorem bounded_prefix_inverses_force_zero_gap
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (e x : H) (v : ℕ → H) (S : ℕ → H →L[ℂ] H)
    (C : ℝ) (hv : Tendsto v atTop (𝓝 x))
    (hbound : ∀ n, ‖S n‖ ≤ C) (hinv : ∀ n, S n (v n) = e)
    (halg : ∀ n, S n ∈ closure (Set.range (fun p : Polynomial ℂ => Polynomial.aeval T p))) :
    e ∈ closure (Set.range (fun p : Polynomial ℂ => (Polynomial.aeval T p) x)) := by
  have hc : 0 ≤ C := (norm_nonneg _).trans (hbound 0)
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hsmall : 0 < ε / (2 * (C + 1)) := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hv) _ hsmall
  have hvN := hN N le_rfl
  rw [dist_eq_norm] at hvN
  have h₁ : ‖S N (v N - x)‖ < ε / 2 := by
    calc
      ‖S N (v N - x)‖ ≤ ‖S N‖ * ‖v N - x‖ := (S N).le_opNorm _
      _ ≤ (C + 1) * ‖v N - x‖ :=
        mul_le_mul_of_nonneg_right (by linarith [hbound N]) (norm_nonneg _)
      _ < ε / 2 := by
        have h := (lt_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp hvN
        nlinarith
  obtain ⟨A, ⟨p, rfl⟩, hp⟩ := Metric.mem_closure_iff.mp (halg N)
    (ε / (2 * (‖x‖ + 1))) (by positivity)
  rw [dist_eq_norm] at hp
  have h₂ : ‖(S N - Polynomial.aeval T p) x‖ < ε / 2 := by
    calc
      _ ≤ ‖S N - Polynomial.aeval T p‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖S N - Polynomial.aeval T p‖ * (‖x‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < ε / 2 := by
        have h := (lt_div_iff₀ (by positivity : 0 < 2 * (‖x‖ + 1))).mp hp
        nlinarith
  refine ⟨(Polynomial.aeval T p) x, ⟨p, rfl⟩, ?_⟩
  rw [dist_eq_norm, ← hinv N]
  calc
    _ = ‖S N (v N - x) + (S N - Polynomial.aeval T p) x‖ := by
      simp only [map_sub, ContinuousLinearMap.sub_apply, sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith



end Problem
