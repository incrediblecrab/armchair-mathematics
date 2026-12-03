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

open Polynomial

theorem lift_tail_polynomial {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] E) (B : F →L[ℂ] F)
    (J : E →ₗ[ℂ] F) (R : Polynomial ℂ) (hJ : ∀ z, J (A z) = (aeval B R) (J z))
    (p : Polynomial ℂ) :
    ∃ r : Polynomial ℂ, ∀ z, J ((aeval A p) z) = (aeval B r) (J z) := by
  have hpow (k : ℕ) (z : E) : J ((A ^ k) z) = ((aeval B R) ^ k) (J z) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' A, mul_apply_eq_comp, hJ, ih, pow_succ' (aeval B R), mul_apply_eq_comp]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨s, hs⟩ := hq
    exact ⟨r + s, fun z => by simp only [map_add, add_apply, hr, hs]⟩
  | monomial n a =>
    refine ⟨C a * R ^ n, fun z => ?_⟩
    simp only [aeval_monomial, map_mul, aeval_C, map_pow, mul_apply_eq_comp,
      ContinuousLinearMap.algebraMap_apply, map_smul, hpow]

theorem companion_common_tail {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] E) (B : F →L[ℂ] F)
    (J L : E →ₗ[ℂ] F) (c : ℂ) (hc : c ≠ 0) (hJ : ∀ z, B (J z) = L z)
    (hL : ∀ z, B (L z) = c • J (A z)) (p q : Polynomial ℂ) :
    ∃ r : Polynomial ℂ, ∀ z,
      J ((aeval A p) z) + L ((aeval A q) z) = (aeval B r) (J z) := by
  let R : Polynomial ℂ := C c⁻¹ * X ^ 2
  have hJA (z : E) : J (A z) = (aeval B R) (J z) := by
    simp only [R, map_mul, aeval_C, map_pow, aeval_X, pow_two, mul_apply_eq_comp,
      ContinuousLinearMap.algebraMap_apply, hJ, hL, smul_smul, inv_mul_cancel₀ hc, one_smul]
  obtain ⟨r, hr⟩ := lift_tail_polynomial A B J R hJA p
  obtain ⟨s, hs⟩ := lift_tail_polynomial A B J R hJA q
  refine ⟨r + X * s, fun z => ?_⟩
  rw [← hJ ((aeval A q) z), hr, hs]
  simp only [map_add, map_mul, aeval_X, add_apply, mul_apply_eq_comp]

#check lp.hasSum_norm
#check lp.hasSum_norm_pow
#check lp.norm_rpow_eq_tsum
#check lp.single_apply
#check summable_nat_add_iff
#check Summable.tendsto_sum_nat_add
#check tendsto_sum_nat_add
#check Summable.tsum_le_tsum_of_inj
#check tsum_le_tsum_of_inj
#check norm_sub_sq
#check norm_sub_sq_real
#check Complex.sq_norm
#check Complex.mul_conj
#check Filter.Tendsto.squeeze_zero
#check tendsto_iff_norm_sub_tendsto_zero



end Problem
