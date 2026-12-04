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
    intro x _
    have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (x - 1) (x + 1)) := by simp
    have hb : IntegrableOn hardyCut (Icc (x - 1) (x + 1)) :=
      hi.mono' hardyCut_measurable.aestronglyMeasurable (Eventually.of_forall hardyCut_bound)
    have hnh : Icc (x - 1) (x + 1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
    first
    | exact ⟨_, mem_nhdsWithin_of_mem_nhds hnh, hb⟩
    | exact ⟨_, hnh, hb.mono_set inter_subset_left⟩
  have htop : hardyCut =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
    apply isBigO_iff.mpr
    exact ⟨1, Eventually.of_forall (fun x => by simpa using hardyCut_bound x)⟩
  have hbot : hardyCut =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-(-s.re - 1))) := by
    apply isBigO_iff.mpr
    refine ⟨1, ?_⟩
    have he : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [he] with x hx
    have hn : x ∉ Ioi (1 : ℝ) := not_lt.mpr hx.le
    simp [hardyCut, hn]
  have hd : DifferentiableAt ℂ (mellin hardyCut) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow hloc htop (by simpa) hbot
      (by change -s.re - 1 < -s.re; linarith)
  rw [show hardyFractMellin = (fun z : ℂ => mellin hardyCut (-z)) from
    funext (fun z => (hardyCut_mellin z).symm)]
  exact hd.comp s (show DifferentiableAt ℂ (fun z : ℂ => -z) s by fun_prop)

-- Use two overlapping convex sets, so neither continuation crosses the pole.
theorem hardy_continue_to_strip {F G : ℂ → ℂ}
    (hF : ∀ z : ℂ, 0 < z.re → z ≠ 1 → DifferentiableAt ℂ F z)
    (hG : ∀ z : ℂ, 0 < z.re → z ≠ 1 → DifferentiableAt ℂ G z)
    (h : ∀ z : ℂ, 1 < z.re → F z = G z)
    {s : ℂ} (hl : 0 < s.re) (hu : s.re < 1) : F s = G s := by
  let A := {z : ℂ | 0 < z.re}
  let B := {z : ℂ | 0 < z.im}
  let C := {z : ℂ | z.re < 1}
  have oA : IsOpen A := isOpen_lt continuous_const Complex.continuous_re
  have oB : IsOpen B := isOpen_lt continuous_const Complex.continuous_im
  have oC : IsOpen C := isOpen_lt Complex.continuous_re continuous_const
  have cA : Convex ℝ A := by
    apply convex_halfSpace_gt (f := Complex.re)
    constructor <;> intros <;> simp
  have cB : Convex ℝ B := by
    apply convex_halfSpace_gt (f := Complex.im)
    constructor <;> intros <;> simp
  have cC : Convex ℝ C := by
    apply convex_halfSpace_lt (f := Complex.re)
    constructor <;> intros <;> simp
  have transfer {U : Set ℂ} (ho : IsOpen U) (hc : Convex ℝ U)
      (hU : ∀ z ∈ U, 0 < z.re ∧ z ≠ 1)
      {p : ℂ} (hp : p ∈ U) (he : F =ᶠ[𝓝 p] G) : EqOn F G U := by
    have hd {f : ℂ → ℂ} (hh : ∀ z : ℂ, 0 < z.re → z ≠ 1 → DifferentiableAt ℂ f z) :
        AnalyticOnNhd ℂ f U := by
      apply DifferentiableOn.analyticOnNhd _ ho
      exact fun z hz => (hh z (hU z hz).1 (hU z hz).2).differentiableWithinAt
    exact (hd hF).eqOn_of_preconnected_of_eventuallyEq (hd hG) hc.isPreconnected hp he
  have hAB : EqOn F G (A ∩ B) := by
    apply transfer (p := (⟨2, 1⟩ : ℂ)) (oA.inter oB) (cA.inter cB)
    · intro z hz
      refine ⟨hz.1, ?_⟩
      rintro rfl
      exact lt_irrefl (0 : ℝ) hz.2
    · change (0 : ℝ) < 2 ∧ (0 : ℝ) < 1
      norm_num
    · have hp : (⟨2, 1⟩ : ℂ) ∈ {z : ℂ | 1 < z.re} := by change (1 : ℝ) < 2; norm_num
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hp] with z hz
      exact h z hz
  have hAC : EqOn F G (A ∩ C) := by
    apply transfer (p := (⟨1/2, 1⟩ : ℂ)) (oA.inter oC) (cA.inter cC)
    · intro z hz
      refine ⟨hz.1, ?_⟩
      rintro rfl
      exact lt_irrefl (1 : ℝ) hz.2
    · change (0 : ℝ) < 1/2 ∧ (1/2 : ℝ) < 1
      norm_num
    · have hp : (⟨1/2, 1⟩ : ℂ) ∈ A ∩ B := by
        change (0 : ℝ) < 1/2 ∧ (0 : ℝ) < 1
        norm_num
      filter_upwards [(oA.inter oB).mem_nhds hp] with z hz
      exact hAB hz
  exact hAC ⟨hl, hu⟩

theorem hardy_filled_pull_strip_of_right
    (hright : ∀ z : ℂ, 1 < z.re →
      (1 - z⁻¹) * riemannZeta z = 1 - (z - 1) * hardyFractMellin z)
    {s : ℂ} (hl : 0 < s.re) (hu : s.re < 1) :
    (1 - s⁻¹) * riemannZeta s = 1 - (s - 1) * hardyFractMellin s := by
  apply hardy_continue_to_strip (F := fun z => (1 - z⁻¹) * riemannZeta z)
    (G := fun z => 1 - (z - 1) * hardyFractMellin z) _ _ hright hl hu
  · intro z hz h1
    have h0 : z ≠ 0 := by rintro rfl; exact lt_irrefl _ hz
    exact (differentiableAt_const.sub (differentiableAt_id.inv h0)).mul
      (differentiableAt_riemannZeta h1)
  · intro z hz _
    exact differentiableAt_const.sub ((differentiableAt_id.sub differentiableAt_const).mul
      (hardyFractMellin_differentiableAt hz))
```
