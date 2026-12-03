```lean
open MeasureTheory Set Filter

namespace PressureFreeTime

abbrev X := EuclideanSpace ℝ (Fin 3)

noncomputable def N (a : X → X) : ℝ := Real.sqrt (∫ x, ‖a x‖ ^ 2)

theorem slice_distance_bound {a b : X → X} {E F : ℝ}
    (ha : Integrable (fun x => ‖a x‖ ^ 2)) (hb : Integrable (fun x => ‖b x‖ ^ 2))
    (hE : (∫ x, ‖a x‖ ^ 2) ≤ E) (hF : (∫ x, ‖b x‖ ^ 2) ≤ F) :
    N (a - b) ≤ Real.sqrt (2 * (E + F)) := by
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∫ x, 2 * (‖a x‖ ^ 2 + ‖b x‖ ^ 2) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
        ((ha.add hb).const_mul 2)
      apply Eventually.of_forall
      intro x
      calc
        ‖a x - b x‖ ^ 2 ≤ (‖a x‖ + ‖b x‖)^2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
        _ ≤ _ := by nlinarith [sq_nonneg (‖a x‖ - ‖b x‖)]
    _ = 2 * ((∫ x, ‖a x‖ ^ 2) + ∫ x, ‖b x‖ ^ 2) := by
      rw [integral_const_mul, integral_add ha hb]
    _ ≤ _ := by linarith

theorem norm_time_integrable {z : X → ℝ → X} {T M : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn (↿z) (univ ×ˢ Icc 0 T))
    (hM : ∀ s ∈ Icc 0 T, N (z · s) ≤ M) :
    IntervalIntegrable (fun s => N (z · s)) volume 0 T := by
  let c : ℝ → ℝ := fun s => min (max s 0) T
  have hc_range (s : ℝ) : c s ∈ Icc 0 T :=
    ⟨le_min (le_max_right _ _) hT, min_le_right _ _⟩
  have hc_fix (s : ℝ) (hs : s ∈ Icc 0 T) : c s = s := by
    simp [c, max_eq_left hs.1, min_eq_left hs.2]
  have hclip : Continuous (fun q : ℝ × X => (q.2, c q.1)) := by
    dsimp [c]
    fun_prop
  have hz : Continuous (fun q : ℝ × X => z q.2 (c q.1)) :=
    continuousOn_univ.mp (hc.comp hclip.continuousOn
      (fun q _ => ⟨mem_univ _, hc_range _⟩))
  have hsquare := hz.norm.pow 2
  have he : StronglyMeasurable (fun s : ℝ => ∫ x : X, ‖z x (c s)‖ ^ 2) := by
    first
    | exact hsquare.stronglyMeasurable.integral_prod_right'
    | exact hsquare.stronglyMeasurable.integral_prod_right
    | exact hsquare.stronglyMeasurable.integral_prod_left'
    | exact hsquare.stronglyMeasurable.integral_prod_left
  have hn : Measurable (fun s => N (z · c s)) :=
    Real.continuous_sqrt.measurable.comp he.measurable
  have hconst : IntegrableOn (fun _ : ℝ => M) (Ioc 0 T) := by simp
  have hi : IntegrableOn (fun s => N (z · c s)) (Ioc 0 T) := by
    apply hconst.mono' hn.aestronglyMeasurable
    apply Eventually.of_forall
    intro s
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hM _ (hc_range _)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
  apply hi.congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
  rw [hc_fix s ⟨hs.1.le, hs.2⟩]

theorem witness_mild_distance_integrable {ν u₀ f v p} (hv : NSGlobalSol ν u₀ f v p)
    {w : X → ℝ → X} {T F : ℝ} (hT : 0 ≤ T)
    (hw : ContinuousOn (↿w) (univ ×ˢ Icc 0 T))
    (hw₂ : ∀ r ∈ Icc 0 T, MemLp (w · r) 2)
    (hF : ∀ r ∈ Icc 0 T, (∫ x, ‖w x r‖ ^ 2) ≤ F) :
    IntervalIntegrable (fun r => N (fun x => v x r - w x r)) volume 0 T := by
  obtain ⟨E, hE⟩ := hv.bounded_energy
  apply norm_time_integrable (z := fun x r => v x r - w x r)
    (M := Real.sqrt (2 * (E + F))) hT
  · have hs : (univ : Set X) ×ˢ Icc 0 T ⊆ univ ×ˢ Ici 0 :=
      fun q hq => ⟨hq.1, hq.2.1⟩
    exact (hv.velocity_smooth.continuousOn.mono hs).sub hw
  · intro r hr
    have hm := hv.square_integrable r hr.1
    have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
    have hv₂ : Integrable (fun x => ‖v x r‖ ^ 2) := by simpa using hi
    have hw' := hw₂ r hr
    exact slice_distance_bound (a := (v · r)) (b := (w · r)) hv₂
      ((memLp_two_iff_integrable_sq_norm hw'.aestronglyMeasurable).1 hw')
      (hE r hr.1).le (hF r hr)

end PressureFreeTime
```
