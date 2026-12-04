```lean
open MeasureTheory Set Filter Asymptotics
open scoped Topology

noncomputable def hardyCut : ℝ → ℂ :=
  (Ioi (1 : ℝ)).indicator (fun t => Complex.ofReal (Int.fract t))

noncomputable def hardyFractMellin (s : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 1, Complex.ofReal (Int.fract t) * (t : ℂ) ^ (-(s + 1))

theorem hardyCut_measurable : Measurable hardyCut :=
  (Complex.continuous_ofReal.measurable.comp
    (show Measurable (fun t : ℝ => Int.fract t) by fun_prop)).indicator measurableSet_Ioi

theorem hardyCut_bound (x : ℝ) : ‖hardyCut x‖ ≤ 1 := by
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · simpa only [hardyCut, indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Int.fract_nonneg x)] using (Int.fract_lt_one x).le
  · simp [hardyCut, hx]

theorem hardyCut_mellin (s : ℂ) : mellin hardyCut (-s) = hardyFractMellin s := by
  have he : (fun t : ℝ => (t : ℂ) ^ (-s - 1) * hardyCut t) =
      (Ioi (1 : ℝ)).indicator
        (fun t : ℝ => Complex.ofReal (Int.fract t) * (t : ℂ) ^ (-(s + 1))) := by
    funext t
    by_cases ht : t ∈ Ioi (1 : ℝ) <;>
      simp [hardyCut, ht, show -s - 1 = -(s + 1) by ring, mul_comm]
  change (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (-s - 1) * hardyCut t) = _
  rw [he, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))]
  rfl

theorem hardyFractMellin_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ hardyFractMellin s := by
  have hloc : LocallyIntegrableOn hardyCut (Ioi 0) volume := by
    intro x hx
    have hfin : volume (Icc (x - 1) (x + 1)) < ⊤ := isCompact_Icc.measure_lt_top
    have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (x - 1) (x + 1)) := by
      first
      | exact integrableOn_const hfin
      | exact integrableOn_const.mpr (Or.inr hfin)
      | simp [integrableOn_const, hfin, hfin.ne]
    have hb : IntegrableOn hardyCut (Icc (x - 1) (x + 1)) :=
      hi.mono' hardyCut_measurable.aestronglyMeasurable (Eventually.of_forall hardyCut_bound)
    have hnh : Icc (x - 1) (x + 1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
    first
    | exact ⟨_, mem_nhdsWithin_of_mem_nhds hnh, hb⟩
    | exact ⟨_, hnh, hb.mono_set inter_subset_left⟩
  have htop : hardyCut =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
    apply isBigO_iff.mpr
    exact ⟨1, Eventually.of_forall (fun x => by simpa using hardyCut_bound x)⟩
  let b := -s.re - 1
  have hbot : hardyCut =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-b)) := by
    apply isBigO_iff.mpr
    refine ⟨1, ?_⟩
    have he : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [he] with x hx
    have hn : x ∉ Ioi (1 : ℝ) := not_lt.mpr hx.le
    simp [hardyCut, hn]
  have hd : DifferentiableAt ℂ (mellin hardyCut) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow hloc htop (by simpa) hbot
      (by dsimp [b]; rw [Complex.neg_re]; linarith)
  rw [show hardyFractMellin = (fun z : ℂ => mellin hardyCut (-z)) from
    funext (fun z => (hardyCut_mellin z).symm)]
  exact hd.comp s (show DifferentiableAt ℂ (fun z : ℂ => -z) s by fun_prop)
```
