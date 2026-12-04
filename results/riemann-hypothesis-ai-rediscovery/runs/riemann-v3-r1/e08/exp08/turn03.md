```lean
open MeasureTheory Set

abbrev MertensUnit := ↥(Set.Icc (0 : ℝ) 1)

theorem mertensGram_zero_of_monomials (L : C(MertensUnit, ℝ) →L[ℝ] ℝ)
    (h : ∀ n : ℕ, L ((Polynomial.X ^ n : Polynomial ℝ).toContinuousMapOn
      (Set.Icc 0 1)) = 0) (f : C(MertensUnit, ℝ)) : L f = 0 := by
  have hp (p : Polynomial ℝ) : L (p.toContinuousMapOn (Set.Icc 0 1)) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have he : (p + q).toContinuousMapOn (Set.Icc 0 1) =
          p.toContinuousMapOn (Set.Icc 0 1) + q.toContinuousMapOn (Set.Icc 0 1) := by
        ext x
        change (p + q).eval (x : ℝ) = p.eval (x : ℝ) + q.eval (x : ℝ)
        simp
      rw [he, map_add, hp, hq, add_zero]
    | monomial n a =>
      have he : (Polynomial.monomial n a).toContinuousMapOn (Set.Icc 0 1) =
          a • (Polynomial.X ^ n : Polynomial ℝ).toContinuousMapOn (Set.Icc 0 1) := by
        ext x
        change (Polynomial.monomial n a).eval (x : ℝ) =
          a * (Polynomial.X ^ n : Polynomial ℝ).eval (x : ℝ)
        simp
      simp [he, h]
  let S := Set.range (fun p : Polynomial ℝ => p.toContinuousMapOn (Set.Icc 0 1))
  have hf : f ∈ closure S := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨p, hpε⟩ := exists_polynomial_near_continuousMap 0 1 f ε hε
    refine ⟨_, ⟨p, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    first | exact hpε | rwa [norm_sub_rev]
  have hc : IsClosed {g : C(MertensUnit, ℝ) | L g = 0} :=
    isClosed_eq L.continuous continuous_const
  exact closure_minimal (fun _ ⟨p, ep⟩ => ep ▸ hp p) hc hf

noncomputable def mertensGram_integralCLM (μ : Measure MertensUnit) [IsFiniteMeasure μ] :
    C(MertensUnit, ℝ) →L[ℝ] ℝ := by
  have hi (f : C(MertensUnit, ℝ)) : Integrable (fun x => f x) μ := by
    apply f.continuous.integrable_of_hasCompactSupport
    first | exact HasCompactSupport.of_compactSpace _ | exact isClosed_tsupport.isCompact
  let L : C(MertensUnit, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add (hi f) (hi g)
      map_smul' := fun a f => by
        change (∫ x, a * f x ∂μ) = a * ∫ x, f x ∂μ
        rw [integral_const_mul] }
  apply L.mkContinuous (μ.real Set.univ)
  intro f
  change ‖∫ x, f x ∂μ‖ ≤ μ.real Set.univ * ‖f‖
  calc
    _ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : MertensUnit, ‖f‖ ∂μ := by
      apply integral_mono (hi f).norm (integrable_const _)
      intro x
      first | exact ContinuousMap.norm_coe_le_norm f x | exact?
    _ = _ := by simp [smul_eq_mul]

theorem mertensGram_measure_moment_unique (μ ν : Measure MertensUnit)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ x : MertensUnit, (x : ℝ)^n ∂μ) =
      ∫ x : MertensUnit, (x : ℝ)^n ∂ν) : μ = ν := by
  have hm (n : ℕ) :
      (mertensGram_integralCLM μ - mertensGram_integralCLM ν)
        ((Polynomial.X ^ n : Polynomial ℝ).toContinuousMapOn (Set.Icc 0 1)) = 0 := by
    change (∫ x : MertensUnit, (Polynomial.X ^ n : Polynomial ℝ).eval (x : ℝ) ∂μ) -
      (∫ x : MertensUnit, (Polynomial.X ^ n : Polynomial ℝ).eval (x : ℝ) ∂ν) = 0
    simpa using sub_eq_zero.mpr (h n)
  have hc (f : C(MertensUnit, ℝ)) : (∫ x, f x ∂μ) = ∫ x, f x ∂ν :=
    sub_eq_zero.mp (mertensGram_zero_of_monomials _ hm f)
  have hb (f : MertensUnit →ᵇ ℝ) : (∫ x, f x ∂μ) = ∫ x, f x ∂ν :=
    hc f.toContinuousMap
  first | exact MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure hb | exact?
```
