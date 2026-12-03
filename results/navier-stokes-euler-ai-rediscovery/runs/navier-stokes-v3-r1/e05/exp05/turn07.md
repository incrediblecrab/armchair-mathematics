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
      change ‖a x - b x‖ ^ 2 ≤ 2 * (‖a x‖ ^ 2 + ‖b x‖ ^ 2)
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
  have hn : Measurable (fun s : ℝ => N (fun x => z x (c s))) :=
    Real.continuous_sqrt.measurable.comp he.measurable
  have hconst : IntegrableOn (fun _ : ℝ => M) (Ioc 0 T) := by simp
  have hi : IntegrableOn (fun s : ℝ => N (fun x => z x (c s))) (Ioc 0 T) := by
    apply hconst.mono' hn.aestronglyMeasurable
    apply Eventually.of_forall
    intro s
    change |Real.sqrt _| ≤ M
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hM _ (hc_range _)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
  apply hi.congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
  simp only [hc_fix s ⟨hs.1.le, hs.2⟩]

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

theorem simultaneous_cutoff_escape {ι : Type*} {a b M : ℝ} {g : ℝ → ℝ}
    {low : ι → ℝ → ℝ} {K : ι → ℝ} (hK : ∀ j, 0 ≤ K j)
    (ha : g a = 0) (hpos : ∃ t ∈ Icc a b, 0 < g t)
    (hM : ∀ t ∈ Icc a b, g t ≤ M)
    (hi : ∀ t ∈ Icc a b, IntervalIntegrable g volume a t)
    (hlow : ∀ j t, t ∈ Icc a b → low j t ≤ K j * ∫ r in a..t, g r) :
    ∃ s ∈ Ioc a b, 0 < g s ∧
      ∀ j, low j s ≤ 2 * K j * (b-a) * g s := by
  let S := g '' Icc a b
  let B := sSup S
  obtain ⟨t, ht, hgt⟩ := hpos
  have hne : S.Nonempty := ⟨_, mem_image_of_mem _ ht⟩
  have hbd : BddAbove S := by
    refine ⟨M, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact hM r hr
  have hsup (r : ℝ) (hr : r ∈ Icc a b) : g r ≤ B :=
    le_csSup hbd (mem_image_of_mem _ hr)
  have hB := hgt.trans_le (hsup t ht)
  have hex : ∃ s ∈ Icc a b, B / 2 < g s := by
    by_contra! h
    have hh : B ≤ B / 2 := by
      apply csSup_le hne
      rintro _ ⟨r, hr, rfl⟩
      exact h r hr
    linarith
  obtain ⟨s, hs, hgs⟩ := hex
  have hgspos : 0 < g s := by linarith
  have hne' : a ≠ s := by
    rintro rfl
    linarith
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 hne', hs.2⟩, hgspos, ?_⟩
  intro j
  have hI : (∫ r in a..s, g r) ≤ (s-a) * B := calc
    _ ≤ ∫ _ in a..s, B := intervalIntegral.integral_mono_on hs.1 (hi s hs)
      (continuous_const.intervalIntegrable _ _) (fun r hr => hsup r ⟨hr.1, hr.2.trans hs.2⟩)
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have hp : (s-a) * B ≤ (b-a) * (2 * g s) :=
    mul_le_mul (sub_le_sub_right hs.2 a) (by linarith) hB.le (sub_nonneg.mpr (hs.1.trans hs.2))
  calc
    low j s ≤ K j * ∫ r in a..s, g r := hlow j s hs
    _ ≤ K j * ((b-a) * (2 * g s)) := mul_le_mul_of_nonneg_left (hI.trans hp) (hK j)
    _ = _ := by ring

end PressureFreeTime
```
