```lean
def repairSweepHit (v b : ℝ × ℝ) (t : ℝ) : Prop :=
  |b.1 + t*v.1| ≤ 1-t ∧ |b.2 + t*v.2| ≤ t

theorem repairSweep_intercept_charge (v : ℝ × ℝ) (B : Set (ℝ × ℝ)) (C : ℝ)
    (hcap : ∀ t h : ℝ, (0 ≤ h ∧ ∃ x y : ℝ,
      |x-h*v.1| ≤ 1-t+h ∧ |x+h*v.1| ≤ 1-t-h ∧
      |y-h*v.2| ≤ t-h ∧ |y+h*v.2| ≤ t+h) →
      (∫ s : ℝ in (-1)..1, h / max (t+h*s) (1-(t+h*s))) ≤ C) :
    (∫⁻ t : ℝ, ENNReal.ofReal (1 / max t (1-t)) *
      volume ({b : ℝ × ℝ | repairSweepHit v b t} ∩ B)) ≤
      ENNReal.ofReal C * volume B := by
  classical
  let W := fun t : ℝ => 1 / max t (1-t)
  have hd (t : ℝ) : 0 < max t (1-t) := by
    linarith only [le_max_left t (1-t), le_max_right t (1-t)]
  have hw : Continuous W :=
    continuous_const.div (continuous_id.max (continuous_const.sub continuous_id))
      (fun t => (hd t).ne')
  have hw₀ (t : ℝ) : 0 ≤ W t := one_div_nonneg.mpr (hd t).le
  have chord (b : ℝ × ℝ) (l u : ℝ) (hlu : l ≤ u)
      (hl : repairSweepHit v b l) (hu : repairSweepHit v b u) :
      (∫ r in l..u, W r) ≤ C := by
    let h := (u-l)/2
    let t := (u+l)/2
    have hh : 0 ≤ h := by dsimp [h]; linarith
    have hm : t-h = l := by dsimp [t,h]; ring
    have hp : t+h = u := by dsimp [t,h]; ring
    have hf := hcap t h ⟨hh, b.1+t*v.1, b.2+t*v.2, by
      convert hl.1 using 1 <;> rw [← hm] <;> ring_nf,
      by convert hu.1 using 1 <;> rw [← hp] <;> ring_nf,
      by convert hl.2 using 1 <;> rw [← hm] <;> ring_nf,
      by convert hu.2 using 1 <;> rw [← hp] <;> ring_nf⟩
    refine le_trans (le_of_eq ?_) hf
    symm
    by_cases hz : h = 0
    · have heq : l = u := by dsimp [h] at hz; linarith
      simp [hz, heq]
    · have hshift : (∫ r in -h..h, W (r+t)) =
          ∫ r in -h+t..h+t, W r := by
        first | apply intervalIntegral.integral_comp_add_right | exact?
      have hscale : (∫ s : ℝ in (-1)..1, W (s*h+t)) =
          h⁻¹ • (∫ r in (-1:ℝ)*h..1*h, W (r+t)) := by
        first
        | exact intervalIntegral.integral_comp_mul_right (fun r => W (r+t)) hz
        | apply intervalIntegral.integral_comp_mul_right <;> assumption
        | exact?
      calc
        _ = ∫ s : ℝ in (-1)..1, h * W (s*h+t) := by
          apply intervalIntegral.integral_congr
          intro s _
          change h / max (t+h*s) (1-(t+h*s)) = h * W (s*h+t)
          rw [show s*h+t = t+h*s by ring]
          simp [W, div_eq_mul_inv]
        _ = _ := by
          rw [intervalIntegral.integral_const_mul, hscale, smul_eq_mul,
            neg_one_mul, one_mul, hshift, ← mul_assoc, mul_inv_cancel₀ hz, one_mul,
            show -h+t = l by linarith only [hm],
            show h+t = u by linarith only [hp]]
  have hj : IsClosed {k : ℝ × (ℝ × ℝ) | repairSweepHit v k.2 k.1} :=
    (isClosed_le (show Continuous (fun k : ℝ × (ℝ × ℝ) => |k.2.1+k.1*v.1|) by
      fun_prop) (show Continuous (fun k : ℝ × (ℝ × ℝ) => 1-k.1) by fun_prop)).inter
    (isClosed_le (show Continuous (fun k : ℝ × (ℝ × ℝ) => |k.2.2+k.1*v.2|) by
      fun_prop) continuous_fst)
  have htclosed (t : ℝ) : IsClosed {b : ℝ × ℝ | repairSweepHit v b t} :=
    hj.preimage (continuous_const.prodMk continuous_id)
  have hbclosed (b : ℝ × ℝ) : IsClosed {t : ℝ | repairSweepHit v b t} :=
    hj.preimage (continuous_id.prodMk continuous_const)
  let F := fun (t : ℝ) (b : ℝ × ℝ) =>
    ({z : ℝ × ℝ | repairSweepHit v z t}).indicator
      (fun _ => ENNReal.ofReal (W t)) b
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (({k : ℝ × (ℝ × ℝ) | repairSweepHit v k.2 k.1}).indicator
      (fun k => ENNReal.ofReal (W k.1)))
    exact (ENNReal.measurable_ofReal.comp (hw.measurable.comp measurable_fst)).indicator
      hj.measurableSet
  have line (b : ℝ × ℝ) : (∫⁻ t : ℝ, F t b) ≤ ENNReal.ofReal C := by
    let S := {t : ℝ | repairSweepHit v b t}
    change (∫⁻ t : ℝ, S.indicator (fun r => ENNReal.ofReal (W r)) t) ≤ _
    rw [lintegral_indicator (hbclosed b).measurableSet]
    by_cases hS : S.Nonempty
    · have hK : IsCompact S := isCompact_Icc.of_isClosed_subset (hbclosed b)
          (show S ⊆ Icc (0:ℝ) 1 from fun r hr => by
            obtain ⟨hx,hy⟩ := (show repairSweepHit v b r from hr)
            exact ⟨(abs_nonneg _).trans hy, by linarith only [hx, abs_nonneg (b.1+r*v.1)]⟩)
      obtain ⟨l,hl⟩ := hK.exists_isLeast hS
      obtain ⟨u,hu⟩ := hK.exists_isGreatest hS
      have hsub : S ⊆ Icc l u := fun r hr => ⟨hl.2 hr,hu.2 hr⟩
      calc
        _ ≤ ∫⁻ r in Icc l u, ENNReal.ofReal (W r) := by
          first
          | exact setLIntegral_mono_set hsub
          | exact lintegral_mono' (Measure.restrict_mono hsub le_rfl) (fun _ => le_rfl)
        _ = ENNReal.ofReal (∫ r in l..u, W r) := by
          rw [intervalIntegral.integral_of_le (hl.2 hu.1), ← integral_Icc_eq_integral_Ioc,
            ofReal_integral_eq_lintegral_ofReal hw.continuousOn.integrableOn_Icc
              (Filter.Eventually.of_forall hw₀)]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (chord b l u (hl.2 hu.1) hl.1 hu.1)
    · change (∫⁻ r in S, ENNReal.ofReal (W r)) ≤ ENNReal.ofReal C
      rw [Set.not_nonempty_iff_eq_empty.mp hS]
      simp
  calc
    _ = ∫⁻ t : ℝ, ∫⁻ b in B, F t b := by
      apply lintegral_congr
      intro t
      simp [F, W, lintegral_indicator (htclosed t).measurableSet,
        Measure.restrict_apply (htclosed t).measurableSet]
    _ = ∫⁻ b in B, ∫⁻ t : ℝ, F t b := by
      first | exact lintegral_lintegral_swap hF.aemeasurable
            | exact lintegral_lintegral_swap hF
    _ ≤ ∫⁻ _ : ℝ × ℝ in B, ENNReal.ofReal C := lintegral_mono line
    _ = _ := by simp

theorem repairSweep_tilted_intercept_charge (v : ℝ × ℝ) (B : Set (ℝ × ℝ)) :
    (∫⁻ t : ℝ, ENNReal.ofReal (1 / max t (1-t)) *
      volume ({b : ℝ × ℝ | repairSweepHit v b t} ∩ B)) ≤
      ENNReal.ofReal (∫ s : ℝ in (-1)..1,
        1 / max (max 1 |v.2| + s) (max 1 |v.1| - s)) * volume B := by
  let A : ℝ := max 1 |v.1|
  let D : ℝ := max 1 |v.2|
  have hA : 1 ≤ A := le_max_left _ _
  have hD : 1 ≤ D := le_max_left _ _
  have hden (s : ℝ) : 0 < max (D+s) (A-s) := by
    linarith only [hA, hD, le_max_left (D+s) (A-s), le_max_right (D+s) (A-s)]
  apply repairSweep_intercept_charge
  rintro t h ⟨hh,x,y,hxm,hxp,hym,hyp⟩
  have bound (r k d z : ℝ) (hm : |z-h*d| ≤ r+k) (hp : |z+h*d| ≤ r-k)
      (hk : |k| = h) : h * max 1 |d| ≤ r := by
    obtain ⟨hl,hu⟩ := abs_le.mp hm
    obtain ⟨hl',hu'⟩ := abs_le.mp hp
    have hkr : |k| ≤ r := abs_le.mpr ⟨by linarith only [hl,hu],
      by linarith only [hl',hu']⟩
    have hv : |h*d| ≤ r := abs_le.mpr ⟨by linarith only [hl',hu],
      by linarith only [hl,hu']⟩
    rw [hk] at hkr
    rw [abs_mul, abs_of_nonneg hh] at hv
    rcases le_total 1 |d| with H | H
    · simpa only [max_eq_right H] using hv
    · simpa only [max_eq_left H, mul_one] using hkr
  have hp : h*A ≤ 1-t := bound (1-t) h v.1 x hxm hxp (abs_of_nonneg hh)
  have hq : h*D ≤ t := bound t (-h) v.2 y
    (by simpa only [sub_eq_add_neg] using hym)
    (by simpa only [sub_neg_eq_add] using hyp)
    (by rw [abs_neg, abs_of_nonneg hh])
  have htime (s : ℝ) : 0 < max (t+h*s) (1-(t+h*s)) := by
    linarith only [le_max_left (t+h*s) (1-(t+h*s)),
      le_max_right (t+h*s) (1-(t+h*s))]
  change (∫ s : ℝ in (-1)..1, h / max (t+h*s) (1-(t+h*s))) ≤
    ∫ s : ℝ in (-1)..1, 1 / max (D+s) (A-s)
  apply intervalIntegral.integral_mono (by norm_num)
  · apply Continuous.intervalIntegrable
    have ht : Continuous (fun s : ℝ => t+h*s) :=
      continuous_const.add (continuous_const.mul continuous_id)
    exact continuous_const.div (ht.max (continuous_const.sub ht)) (fun s => (htime s).ne')
  · apply Continuous.intervalIntegrable
    have hl : Continuous (fun s : ℝ => D+s) := continuous_const.add continuous_id
    have hr : Continuous (fun s : ℝ => A-s) := continuous_const.sub continuous_id
    exact continuous_const.div (hl.max hr) (fun s => (hden s).ne')
  · intro s
    apply (div_le_div_iff₀ (htime s) (hden s)).2
    rw [one_mul]
    rcases le_total (D+s) (A-s) with H | H
    · rw [max_eq_right H, mul_sub]
      linarith only [hp, le_max_right (t+h*s) (1-(t+h*s))]
    · rw [max_eq_left H, mul_add]
      linarith only [hq, le_max_left (t+h*s) (1-(t+h*s))]
```
