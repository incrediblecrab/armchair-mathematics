```lean
theorem rational_dominant_xi_jet_of_notP (hn : ¬ P) :
    ∃ (a b r : ℚ) (M m : ℕ),
      let c : ℂ := ⟨(a : ℝ), (b : ℝ)⟩
      let A := fun j : ℕ => (j.factorial : ℂ)⁻¹ * iteratedDeriv j cayleyFilledXi c
      0 < m ∧ 0 < (r : ℝ) ∧ (r : ℝ) < 1 ∧
      1 / 2 + (r : ℝ) < c.re ∧ c.re + (r : ℝ) < 1 ∧
      (∀ w ∈ Metric.sphere c 1, ‖cayleyFilledXi w‖ ≤ (M : ℝ)) ∧
      (∑ j ∈ Finset.range m, ‖A j‖ * (r : ℝ) ^ j) +
        (M : ℝ) * (r : ℝ) ^ (m + 1) / (1 - (r : ℝ)) <
        ‖A m‖ * (r : ℝ) ^ m := by
  classical
  obtain ⟨s, hl, hu, hz⟩ := counterexample_in_right_strip.mp hn
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hu
  have hs := (cayleyFilledXi_eq_zero_iff hl h1).2 hz
  let A (j : ℕ) (z : ℂ) := (j.factorial : ℂ)⁻¹ * iteratedDeriv j cayleyFilledXi z
  have hex : ∃ j, A j s ≠ 0 := by
    by_contra! hall
    have hball : (0 : ℂ) ∈ Metric.ball s (dist 0 s + 1) :=
      Metric.mem_ball.mpr (by linarith)
    have ht : (∑' j : ℕ, A j s * ((0 : ℂ) - s) ^ j) = cayleyFilledXi 0 :=
      Complex.taylorSeries_eq_on_ball' hball cayleyFilledXi_entire.differentiableOn
    simp [hall, cayleyFilledXi_endpoints.1] at ht
  let m := Nat.find hex
  have ham : A m s ≠ 0 := Nat.find_spec hex
  have hmin (j : ℕ) (hj : j < m) : A j s = 0 := by
    simpa using Nat.find_min hex hj
  have hm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro he
    apply ham
    simp [he, A, hs]
  obtain ⟨p, hp, hmax⟩ := (isCompact_closedBall s (2 : ℝ)).exists_isMaxOn
    (show (Metric.closedBall s 2).Nonempty from ⟨s, Metric.mem_closedBall_self (by norm_num)⟩)
    cayleyFilledXi_entire.continuous.norm.continuousOn
  obtain ⟨M, hM⟩ := exists_nat_gt ‖cayleyFilledXi p‖
  have bound (z : ℂ) (hz : z ∈ Metric.closedBall s 2) : ‖cayleyFilledXi z‖ ≤ (M : ℝ) := by
    apply le_trans _ hM.le
    first | exact hmax hz | exact hmax z hz | exact (isMaxOn_iff.mp hmax) z hz
  have hpM : 0 < 2 * ((M : ℝ) + 1) := by positivity
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn
    (lt_min (lt_min (sub_pos.mpr hl) (sub_pos.mpr hu))
      (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (div_pos (norm_pos_iff.mpr ham) hpM)))
  have hrs := lt_min_iff.mp hr
  obtain ⟨hrl, hru⟩ := lt_min_iff.mp hrs.1
  obtain ⟨hrhalf, hrjet⟩ := lt_min_iff.mp hrs.2
  have hr1 : (r : ℝ) < 1 := by linarith
  have htail : (M : ℝ) * (r : ℝ) ^ (m + 1) / (1 - (r : ℝ)) <
      ‖A m s‖ * (r : ℝ) ^ m := by
    have hmul := (lt_div_iff₀ hpM).mp hrjet
    have hsmall : (M : ℝ) * (r : ℝ) < ‖A m s‖ * (1 - (r : ℝ)) := by
      nlinarith only [hmul, hr0,
        mul_nonneg (norm_nonneg (A m s)) (sub_nonneg.mpr hrhalf.le)]
    apply (div_lt_iff₀ (sub_pos.mpr hr1)).2
    calc
      _ = ((M : ℝ) * (r : ℝ)) * (r : ℝ) ^ m := by rw [pow_succ]; ring
      _ < _ := (mul_lt_mul_of_pos_right hsmall (pow_pos hr0 m)).trans_eq (by ring)
  have han (j : ℕ) (z : ℂ) : AnalyticAt ℂ (iteratedDeriv j cayleyFilledXi) z := by
    induction j generalizing z with
    | zero =>
      have h : AnalyticOnNhd ℂ cayleyFilledXi Set.univ :=
        cayleyFilledXi_entire.differentiableOn.analyticOnNhd isOpen_univ
      simpa using h z (Set.mem_univ z)
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact (ih z).deriv
  have hAc (j : ℕ) : Continuous (A j) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact continuousAt_const.mul (han j z).continuousAt
  let L (z : ℂ) := (∑ j ∈ Finset.range m, ‖A j z‖ * (r : ℝ) ^ j) +
    (M : ℝ) * (r : ℝ) ^ (m + 1) / (1 - (r : ℝ))
  let D (z : ℂ) := ‖A m z‖ * (r : ℝ) ^ m
  have hL : Continuous L := by
    dsimp only [L]
    first
    | exact (continuous_finset_sum _ (fun j _ => (hAc j).norm.mul continuous_const)).add
        continuous_const
    | fun_prop (disch := exact hAc _)
  have hD : Continuous D := (hAc m).norm.mul continuous_const
  have hzsum : (∑ j ∈ Finset.range m, ‖A j s‖ * (r : ℝ) ^ j) = 0 :=
    Finset.sum_eq_zero (fun j hj => by rw [hmin j (Finset.mem_range.mp hj), norm_zero, zero_mul])
  have hstrict : L s < D s := by simpa only [L, D, hzsum, zero_add] using htail
  let U := ({z : ℂ | 1 / 2 + (r : ℝ) < z.re} ∩ {z : ℂ | z.re + (r : ℝ) < 1}) ∩
    (Metric.ball s 1 ∩ {z : ℂ | L z < D z})
  have hopen : IsOpen U :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (Complex.continuous_re.add continuous_const) continuous_const)).inter
      (Metric.isOpen_ball.inter (isOpen_lt hL hD))
  have hsU : s ∈ U := ⟨⟨show 1 / 2 + (r : ℝ) < s.re by linarith,
    show s.re + (r : ℝ) < 1 by linarith⟩, Metric.mem_ball_self (by norm_num), hstrict⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen s hsU
  obtain ⟨a, a', b, b', _, has, hsa', _, hbs, hsb', hrect⟩ :=
    rational_rectangle_inside_ball hl hu hδ
  let c : ℂ := ⟨(a : ℝ), (b : ℝ)⟩
  have hcU : c ∈ U := hsub (Metric.mem_ball.mpr
    (hrect c le_rfl (has.trans hsa').le le_rfl (hbs.trans hsb').le))
  refine ⟨a, b, r, M, m, hm, hr0, hr1, hcU.1.1, hcU.1.2, ?_, hcU.2.2⟩
  intro w hw
  apply bound w
  apply Metric.mem_closedBall.mpr
  have hws : dist w c = 1 := Metric.mem_sphere.mp hw
  have hcs : dist c s < 1 := Metric.mem_ball.mp hcU.2.1
  linarith only [dist_triangle w c s, hws, hcs]
```
