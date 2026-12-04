```lean
open MeasureTheory Set
open scoped ENNReal

namespace HelicalSpending

def shell {X : Type*} (q : X → ℝ) (j : ℕ) : Set X :=
  q ⁻¹' Ico ((2 : ℝ)^j) (2^(j+1))

theorem shell_meas {X : Type*} [MeasurableSpace X] {q : X → ℝ}
    (hq : Measurable q) (j : ℕ) : MeasurableSet (shell q j) :=
  hq measurableSet_Ico

theorem shell_disjoint {X : Type*} (q : X → ℝ) :
    Pairwise (Function.onFun Disjoint (shell q)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  change 2^i ≤ q x ∧ q x < 2^(i+1) at hi
  change 2^j ≤ q x ∧ q x < 2^(j+1) at hj
  rcases lt_or_gt_of_ne hij with h | h
  · have hb := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hb.trans hj.1)) hi.2
  · have hb := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hb.trans hi.1)) hj.2

theorem shell_union {X : Type*} (q : X → ℝ) :
    (⋃ j : ℕ, shell q j) = {x | 1 ≤ q x} := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hj.1
  · intro hx
    change 1 ≤ q x at hx
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ) < 2)
    exact mem_iUnion.mpr ⟨j, hj, hj'⟩

theorem integrated_shell_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (q : X → ℝ) (hq : Measurable q) (W Z : X → ℝ≥0∞) (hZ : Measurable Z)
    (b : ℕ → ℝ≥0∞)
    (hb : ∀ j, ∀ x ∈ shell q j, W x ≤ b j * Z x) :
    (∫⁻ x in {x | 1 ≤ q x}, W x ∂μ) ≤
      ∑' j, b j * ∫⁻ x in shell q j, Z x ∂μ := by
  rw [← shell_union q, lintegral_iUnion (shell_meas hq) (shell_disjoint q)]
  apply ENNReal.tsum_le_tsum
  intro j
  calc
    _ ≤ ∫⁻ x in shell q j, b j * Z x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := μ) (shell_meas hq j)] with x hx
      exact hb j x hx
    _ = _ := lintegral_const_mul _ hZ

end HelicalSpending

#check exists_nat_pow_near
#check ENNReal.tsum_mul_left
#check ofReal_integral_eq_lintegral_ofReal
#check integral_mul_le_Lp_mul_Lq_of_nonneg
#check MemLp.integrable_mul
#check MemLp.mul
#check eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm
#check eLpNorm_mul_le
#check Real.rpow_mul
#check crossProduct
#check Matrix.det_fin_three
```
