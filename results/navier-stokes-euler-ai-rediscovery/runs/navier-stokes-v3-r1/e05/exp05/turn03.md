```lean
open MeasureTheory Set Filter
open scoped RealInnerProductSpace

namespace PressureFree

abbrev X := EuclideanSpace ℝ (Fin 3)

noncomputable def N (a : X → X) : ℝ := Real.sqrt (∫ x, ‖a x‖ ^ 2)

theorem witness_slice {ν u₀ f v p} (h : NSGlobalSol ν u₀ f v p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, MemLp (v · t) 2 ∧ N (v · t) ≤ M := by
  obtain ⟨E, hE⟩ := h.bounded_energy
  refine ⟨Real.sqrt E, Real.sqrt_nonneg _, ?_⟩
  intro t ht
  have hm : MapsTo (fun x : X => (x,t)) univ (univ ×ˢ Ici 0) :=
    fun x _ => ⟨mem_univ x, ht⟩
  have hc : Continuous (v · t) :=
    continuousOn_univ.mp (h.velocity_smooth.continuousOn.comp (by fun_prop) hm)
  exact ⟨(h.square_integrable t ht).mono hc.aestronglyMeasurable
    (Eventually.of_forall fun x => by simp), Real.sqrt_le_sqrt (hE t ht).le⟩

theorem product_bound {a b : X → X} (ha : MemLp a 2) (hb : MemLp b 2) :
    (∫ x, ‖a x‖ * ‖b x‖) ≤ N a * N b := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := a) (g := b) (by simpa using ha) (by simpa using hb)
  simpa [N, Real.sqrt_eq_rpow, Real.rpow_ofNat, one_div] using h

theorem pairing_bound {a b : X → X} (ha : MemLp a 2) (hb : MemLp b 2) :
    |∫ x, ⟪a x, b x⟫_ℝ| ≤ N a * N b := by
  calc
    _ ≤ ∫ x, |⟪a x, b x⟫_ℝ| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (fun x => ⟪a x, b x⟫_ℝ))
    _ ≤ ∫ x, ‖a x‖ * ‖b x‖ :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        (ha.norm.integrable_mul hb.norm)
        (Eventually.of_forall fun x => abs_real_inner_le_norm _ _)
    _ ≤ _ := product_bound ha hb

theorem stress_pointwise (a b : X) (A : X →L[ℝ] X) :
    |⟪a, A a⟫_ℝ - ⟪b, A b⟫_ℝ| ≤ ‖A‖ * ((‖a‖ + ‖b‖) * ‖a - b‖) := by
  have he : ⟪a, A a⟫_ℝ - ⟪b, A b⟫_ℝ =
      ⟪a, A (a - b)⟫_ℝ + ⟪a - b, A b⟫_ℝ := by
    rw [map_sub, inner_sub_right, inner_sub_left]
    ring
  rw [he]
  calc
    _ ≤ |⟪a, A (a - b)⟫_ℝ| + |⟪a - b, A b⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖a‖ * ‖A (a - b)‖ + ‖a - b‖ * ‖A b‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖a‖ * (‖A‖ * ‖a - b‖) + ‖a - b‖ * (‖A‖ * ‖b‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))
    _ = _ := by ring

theorem stress_test_bound {a b : X → X} (ha : MemLp a 2) (hb : MemLp b 2)
    (A : X → X →L[ℝ] X) {L : ℝ} (hL : 0 ≤ L) (hA : ∀ x, ‖A x‖ ≤ L) :
    (∫ x, |⟪a x, A x (a x)⟫_ℝ - ⟪b x, A x (b x)⟫_ℝ|) ≤
      L * ((N a + N b) * N (a - b)) := by
  let z := a - b
  have hz : MemLp z 2 := ha.sub hb
  have hi : Integrable (fun x => (‖a x‖ + ‖b x‖) * ‖z x‖) :=
    (ha.norm.add hb.norm).integrable_mul hz.norm
  have hmaj (x : X) : |⟪a x, A x (a x)⟫_ℝ - ⟪b x, A x (b x)⟫_ℝ| ≤
      L * ((‖a x‖ + ‖b x‖) * ‖z x‖) :=
    (stress_pointwise _ _ _).trans (mul_le_mul_of_nonneg_right (hA x) (by positivity))
  calc
    _ ≤ ∫ x, L * ((‖a x‖ + ‖b x‖) * ‖z x‖) :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        (hi.const_mul L) (Eventually.of_forall hmaj)
    _ = L * ((∫ x, ‖a x‖ * ‖z x‖) + ∫ x, ‖b x‖ * ‖z x‖) := by
      simp_rw [integral_const_mul, add_mul]
      rw [integral_add (ha.norm.integrable_mul hz.norm) (hb.norm.integrable_mul hz.norm)]
    _ ≤ L * (N a * N z + N b * N z) := mul_le_mul_of_nonneg_left
      (add_le_add (product_bound ha hz) (product_bound hb hz)) hL
    _ = _ := by rw [← add_mul]

#check eLpNorm_mono_ae
#check intervalIntegral.integral_mono_on
#check intervalIntegral.integral_pos_of_pos_on
#check intervalIntegral.integral_eq_sub_of_hasDerivAt
#check intervalIntegral.integral_congr
#check MeasureTheory.integral_indicator
#check MeasureTheory.Integrable.inner

end PressureFree
```
