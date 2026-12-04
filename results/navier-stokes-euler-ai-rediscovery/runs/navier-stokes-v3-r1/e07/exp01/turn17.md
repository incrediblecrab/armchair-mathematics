```lean
open MeasureTheory Filter Set
open scoped ENNReal Topology

theorem shell_cube_bound_of_truncations {α V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] {μ : Measure α} {w : ℕ → α → V} {u : α → V}
    (hu : AEStronglyMeasurable u μ) (hc : TendstoInMeasure μ w atTop u)
    (hi : ∀ n, Integrable (fun x => ‖w n x‖^3) μ)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ n, (∫ x, ‖w n x‖^3 ∂μ) ≤ M) :
    Integrable (fun x => ‖u x‖^3) μ ∧ (∫ x, ‖u x‖^3 ∂μ) ≤ M := by
  obtain ⟨ns, _, hns⟩ := hc.exists_seq_tendsto_ae
  let G (i : ℕ) (x : α) := ENNReal.ofReal (‖w (ns i) x‖^3)
  have hm (i : ℕ) : AEMeasurable (G i) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hi (ns i)).aemeasurable
  have heq : ∀ᵐ x ∂μ, ENNReal.ofReal (‖u x‖^3) = liminf (fun i => G i x) atTop := by
    filter_upwards [hns] with x hx
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (hx.norm.pow 3)).liminf_eq.symm
  have hGb (i : ℕ) : (∫⁻ x, G i x ∂μ) ≤ ENNReal.ofReal M := by
    change (∫⁻ x, ENNReal.ofReal (‖w (ns i) x‖^3) ∂μ) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (hi (ns i))
      (Eventually.of_forall fun x => pow_nonneg (norm_nonneg (w (ns i) x)) 3)]
    exact ENNReal.ofReal_le_ofReal (hb (ns i))
  have hl : (∫⁻ x, ENNReal.ofReal (‖u x‖^3) ∂μ) ≤ ENNReal.ofReal M := calc
    _ = ∫⁻ x, liminf (fun i => G i x) atTop ∂μ := lintegral_congr_ae heq
    _ ≤ liminf (fun i => ∫⁻ x, G i x ∂μ) atTop := lintegral_liminf_le' hm
    _ ≤ _ := liminf_le_of_frequently_le (Eventually.of_forall hGb).frequently
  have hn (x : α) : 0 ≤ ‖u x‖^3 := pow_nonneg (norm_nonneg _) 3
  have hI : Integrable (fun x => ‖u x‖^3) μ := by
    refine ⟨hu.norm.pow 3, ?_⟩
    change (∫⁻ x, ‖‖u x‖^3‖ₑ ∂μ) < ⊤
    have eq (x : α) : ‖‖u x‖^3‖ₑ = ENNReal.ofReal (‖u x‖^3) := by
      rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_of_nonneg (hn x)]
    simp only [eq]
    exact hl.trans_lt ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hn)] at hl
  refine ⟨hI, ?_⟩
  simpa only [ENNReal.toReal_ofReal hM, ENNReal.toReal_ofReal (integral_nonneg hn)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hl

#check Filter.Frequently.exists_seq_tendsto
#check exists_seq_tendsto
#check tendsto_one_div_add_atTop_nhds_zero_nat
#check tendsto_nhdsWithin_iff
#check tendsto_atTop
```
