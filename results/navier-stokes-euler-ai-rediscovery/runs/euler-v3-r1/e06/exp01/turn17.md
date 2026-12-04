```lean
namespace VortexTube.CompactCore

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem compact_solenoidal_admissible {u : X → X}
    (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    (hd : ∀ x, divR u x = 0) : AdmissibleInit u := by
  refine ⟨hu, hd, ?_⟩
  intro m K
  let D := iteratedFDeriv ℝ m u
  have hc : Continuous D :=
    ContDiff.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top) hu
  have hD : HasCompactSupport D := by
    first | exact hs.iteratedFDeriv ℝ m | exact hs.iteratedFDeriv m | exact?
  let g := fun x : X => ‖D x‖ * (1 + ‖x‖) ^ K
  have cg : Continuous g := by
    unfold g
    apply hc.norm.mul
    fun_prop (disch := positivity)
  have hk : IsCompact (tsupport D) := hD
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn cg.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  change ‖D x‖ ≤ max C 0 / (1 + ‖x‖) ^ K
  apply (le_div_iff₀ (by positivity)).2
  by_cases hx : D x = 0
  · simpa only [hx, norm_zero, zero_mul] using (le_max_right C 0)
  · have hm : x ∈ tsupport D := subset_tsupport D hx
    exact (le_abs_self (g x)).trans ((hC x hm).trans (le_max_left _ _))

-- A single compact template U generates v(x,t)=ε⁻¹ᐟ² U(x/√ε),
-- with ε=1-t. The affine core of U is exact unforced Euler locally.
-- The compact template need not and does not solve Euler globally.
#check MeasureTheory.integral_comp_smul
#check MeasureTheory.integral_comp_smul_of_nonneg
#check Module.finrank_euclideanSpace
#check MeasureTheory.integral_comp_inv_smul

theorem dyadic_budget_sum (N : ℕ) :
    (∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1) / 2) =
      (1 - (1 / 2 : ℝ) ^ N) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

end VortexTube.CompactCore
```
