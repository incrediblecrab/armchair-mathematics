```lean
open MeasureTheory Set Filter Asymptotics
open scoped Topology

noncomputable def hardyFractMellin (s : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 1, Complex.ofReal (Int.fract t) * (t : ℂ) ^ (-(s + 1))

theorem hardy_right_identity {s : ℂ} (hs : 1 < s.re) :
    (1 - s⁻¹) * riemannZeta s = 1 - (s - 1) * hardyFractMellin s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hcard (n : ℕ) : (Finset.Icc 1 n).card = n := by simp
  have hO : (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Real.rpow_one] using
      (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)
  have hz : riemannZeta s = s * ∫ t : ℝ in Ioi 1, (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := calc
    _ = LSeries (fun _ : ℕ => (1 : ℂ)) s := (LSeries_one_eq_riemannZeta hs).symm
    _ = _ := by
      simpa only [Complex.ofReal_one, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] using
        (LSeries_eq_mul_integral_of_nonneg (fun _ => (1 : ℝ))
          (by norm_num : (0 : ℝ) ≤ 1) hs hO (fun _ => zero_le_one))
  have ha : (-s).re < -1 := by simpa using hs
  have ha' : (-(s + 1)).re < -1 := by
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]; linarith
  have hi := integrableOn_Ioi_cpow_of_lt ha (by norm_num : (0 : ℝ) < 1)
  have hi' := integrableOn_Ioi_cpow_of_lt ha' (by norm_num : (0 : ℝ) < 1)
  have hm : Measurable (fun t : ℝ => Complex.ofReal (Int.fract t)) :=
    Complex.continuous_ofReal.measurable.comp
      (show Measurable (fun t : ℝ => Int.fract t) by fun_prop)
  have hf : IntegrableOn
      (fun t : ℝ => Complex.ofReal (Int.fract t) * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
    apply hi'.norm.mono' (hm.aestronglyMeasurable.mul hi'.aestronglyMeasurable)
    apply Eventually.of_forall
    intro t
    change ‖Complex.ofReal (Int.fract t) * (t : ℂ) ^ (-(s + 1))‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one t).le
  have he : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 1),
      (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (t : ℂ) ^ (-s) - Complex.ofReal (Int.fract t) * (t : ℂ) ^ (-(s + 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hfloor : (⌊t⌋₊ : ℝ) = t - Int.fract t := by
      rw [Int.fract, sub_sub_cancel]
      exact_mod_cast Int.natCast_floor_eq_floor ht0.le
    have hfloorC : (⌊t⌋₊ : ℂ) = (t : ℂ) - Complex.ofReal (Int.fract t) := by
      simpa only [Complex.ofReal_natCast, Complex.ofReal_sub] using
        congrArg Complex.ofReal hfloor
    rw [hfloorC, sub_mul]
    apply congrArg (fun z : ℂ => z - Complex.ofReal (Int.fract t) * (t : ℂ) ^ (-(s + 1)))
    calc
      _ = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(s + 1)) := by rw [Complex.cpow_one]
      _ = _ := by rw [← Complex.cpow_add _ _ htC]; congr 1 <;> ring
  have hdiv : riemannZeta s / s = (s - 1)⁻¹ - hardyFractMellin s := by
    unfold hardyFractMellin
    rw [hz, mul_div_cancel_left₀ _ hs0, integral_congr_ae he,
      integral_sub hi hf, integral_Ioi_cpow_of_lt ha (by norm_num : (0 : ℝ) < 1)]
    simp [show -s + 1 = -(s - 1) by ring, div_eq_mul_inv] <;>
      field_simp [sub_ne_zero.mpr hs1, sub_ne_zero.mpr hs1.symm] <;> ring
  calc
    _ = (s - 1) * (riemannZeta s / s) := by field_simp [hs0]
    _ = _ := by rw [hdiv, mul_sub, mul_inv_cancel₀ (sub_ne_zero.mpr hs1)]

theorem hardyFractMellin_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ hardyFractMellin s := by
  let f : ℝ → ℂ := (Ioi (1 : ℝ)).indicator (fun t => Complex.ofReal (Int.fract t))
  have hm : Measurable f :=
    (Complex.continuous_ofReal.measurable.comp
      (show Measurable (fun t : ℝ => Int.fract t) by fun_prop)).indicator measurableSet_Ioi
  have hb (x : ℝ) : ‖f x‖ ≤ 1 := by
    by_cases hx : x ∈ Ioi (1 : ℝ)
    · simpa only [f, indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Int.fract_nonneg x)] using (Int.fract_lt_one x).le
    · simp [f, hx]
  have hloc : LocallyIntegrableOn f (Ioi 0) volume := by
    intro x _
    have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (x - 1) (x + 1)) := by simp
    have hnh : Icc (x - 1) (x + 1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hnh,
      hi.mono' hm.aestronglyMeasurable (Eventually.of_forall hb)⟩
  have htop : f =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
    apply isBigO_iff.mpr
    exact ⟨1, Eventually.of_forall (fun x => by simpa using hb x)⟩
  have hbot : f =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-(-s.re - 1))) := by
    apply isBigO_iff.mpr
    refine ⟨1, ?_⟩
    have he : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [he] with x hx
    have hn : x ∉ Ioi (1 : ℝ) := not_lt.mpr hx.le
    simp [f, hn]
  have hd : DifferentiableAt ℂ (mellin f) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow hloc htop (by simpa) hbot
      (by change -s.re - 1 < -s.re; linarith)
  have heq : hardyFractMellin = (fun z : ℂ => mellin f (-z)) := by
    funext z
    symm
    have he : (fun t : ℝ => (t : ℂ) ^ (-z - 1) * f t) =
        (Ioi (1 : ℝ)).indicator
          (fun t : ℝ => Complex.ofReal (Int.fract t) * (t : ℂ) ^ (-(z + 1))) := by
      funext t
      by_cases ht : t ∈ Ioi (1 : ℝ) <;>
        simp [f, ht, show -z - 1 = -(z + 1) by ring, mul_comm]
    change (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (-z - 1) * f t) = _
    rw [he, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))]
    rfl
  rw [heq]
  exact hd.comp s (show DifferentiableAt ℂ (fun z : ℂ => -z) s by fun_prop)

theorem hardy_strip_identity {s : ℂ} (hl : 0 < s.re) (hu : s.re < 1) :
    (1 - s⁻¹) * riemannZeta s = 1 - (s - 1) * hardyFractMellin s := by
  let F (z : ℂ) := (1 - z⁻¹) * riemannZeta z
  let G (z : ℂ) := 1 - (z - 1) * hardyFractMellin z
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
    have hF : DifferentiableOn ℂ F U := by
      intro z hz
      obtain ⟨hpos, h1⟩ := hU z hz
      have h0 : z ≠ 0 := by rintro rfl; exact lt_irrefl _ hpos
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.mul _ (differentiableAt_riemannZeta h1)
      fun_prop (disch := assumption)
    have hG : DifferentiableOn ℂ G U := by
      intro z hz
      have hd := hardyFractMellin_differentiableAt (hU z hz).1
      apply DifferentiableAt.differentiableWithinAt
      dsimp only [G]
      fun_prop (disch := assumption)
    exact (hF.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
      (hG.analyticOnNhd ho) hc.isPreconnected hp he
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
      exact hardy_right_identity hz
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

theorem hardy_zero_mellin_constraint {s : ℂ} (hl : 1 / 2 < s.re) (hz : riemannZeta s = 0) :
    (s - 1) * hardyFractMellin s = 1 := by
  have hu : s.re < 1 :=
    lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hz)
  have h := hardy_strip_identity (show 0 < s.re by linarith) hu
  rw [hz, mul_zero] at h
  exact (sub_eq_zero.mp h.symm).symm
```
