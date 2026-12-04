```lean
open scoped ENNReal

theorem twoRail_transverse_loss_bound
    {m : ℕ} (B C : Set (ℝ × ℝ)) (D : Fin m → Set (ℝ × ℝ))
    (d : Fin m → ℝ → ℝ × ℝ)
    (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hD : ∀ i, MeasurableSet (D i))
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) (1-t),
      ∀ y ∈ Icc (0 : ℝ) t,
        (t,x) ∈ B ∨ (t,y) ∈ C ∨ ∃ i, (x,y) + d i t ∈ D i) :
    (∫⁻ t : ℝ in Icc 0 1,
      (ENNReal.ofReal (1-t) * ENNReal.ofReal t - ∑ i, volume (D i)) /
        ENNReal.ofReal (max t (1-t))) ≤ volume B + volume C := by
  classical
  let row (t : ℝ) : Set ℝ := Prod.mk t ⁻¹' B
  let col (t : ℝ) : Set ℝ := Prod.mk t ⁻¹' C
  have rect (s v : Set ℝ) :
      volume (s ×ˢ v) = volume s * volume v := by
    change ((volume : Measure ℝ).prod volume) (s ×ˢ v) = _
    simp
  have slice (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (ENNReal.ofReal (1-t) * ENNReal.ofReal t - ∑ i, volume (D i)) /
        ENNReal.ofReal (max t (1-t)) ≤ volume (row t) + volume (col t) := by
    let X := Icc (0 : ℝ) (1-t)
    let Y := Icc (0 : ℝ) t
    let T (i : Fin m) : Set (ℝ × ℝ) := (fun z => z + d i t) ⁻¹' D i
    have hT (i : Fin m) : volume (T i) = volume (D i) :=
      (measurePreserving_add_right volume (d i t)).measure_preimage
        (hD i).nullMeasurableSet
    have hU : volume (⋃ i, T i) ≤ ∑ i, volume (D i) := by
      simpa only [tsum_fintype, hT] using (measure_iUnion_le (μ := volume) T)
    have hsub :
        X ×ˢ Y ⊆ ((row t ×ˢ Y) ∪ (X ×ˢ col t)) ∪ ⋃ i, T i := by
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      rcases hc t ht x hx y hy with h | h | ⟨i,hi⟩
      · exact Or.inl (Or.inl ⟨h,hy⟩)
      · exact Or.inl (Or.inr ⟨hx,h⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨i,hi⟩)
    have hx : volume X = ENNReal.ofReal (1-t) := by simp [X, Real.volume_Icc]
    have hy : volume Y = ENNReal.ofReal t := by simp [Y, Real.volume_Icc]
    have hbudget :
        ENNReal.ofReal (1-t) * ENNReal.ofReal t ≤
          (volume (row t) * ENNReal.ofReal t +
            ENNReal.ofReal (1-t) * volume (col t)) + ∑ i, volume (D i) := by
      calc
        _ = volume (X ×ˢ Y) := by rw [rect, hx, hy]
        _ ≤ volume (((row t ×ˢ Y) ∪ (X ×ˢ col t)) ∪ ⋃ i, T i) := measure_mono hsub
        _ ≤ volume ((row t ×ˢ Y) ∪ (X ×ˢ col t)) + volume (⋃ i, T i) :=
          measure_union_le _ _
        _ ≤ (volume (row t ×ˢ Y) + volume (X ×ˢ col t)) + ∑ i, volume (D i) :=
          add_le_add (measure_union_le _ _) hU
        _ = _ := by rw [rect, rect, hx, hy]
    let W := ENNReal.ofReal (max t (1-t))
    have hp : 0 < max t (1-t) := by
      linarith [le_max_left t (1-t), le_max_right t (1-t)]
    have hw : W ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
    have scale {v : ℝ≥0∞} (hv : v ≤ W) : v * W⁻¹ ≤ 1 := calc
      _ ≤ W * W⁻¹ := mul_le_mul_of_nonneg_right hv bot_le
      _ = 1 := ENNReal.mul_inv_cancel hw (by simp [W])
    have h₁ := scale (v := ENNReal.ofReal t)
      (ENNReal.ofReal_le_ofReal (le_max_left t (1-t)))
    have h₂ := scale (v := ENNReal.ofReal (1-t))
      (ENNReal.ofReal_le_ofReal (le_max_right t (1-t)))
    change (_ - _) / W ≤ _
    rw [div_eq_mul_inv]
    calc
      _ ≤ (volume (row t) * ENNReal.ofReal t +
            ENNReal.ofReal (1-t) * volume (col t)) * W⁻¹ :=
        mul_le_mul_of_nonneg_right (tsub_le_iff_right.mpr hbudget) bot_le
      _ = volume (row t) * (ENNReal.ofReal t * W⁻¹) +
            volume (col t) * (ENNReal.ofReal (1-t) * W⁻¹) := by rw [add_mul]; ac_rfl
      _ ≤ volume (row t) * 1 + volume (col t) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ bot_le)
          (mul_le_mul_of_nonneg_left h₂ bot_le)
      _ = _ := by simp
  have hrow : Measurable (fun t : ℝ => volume (row t)) := by
    dsimp only [row]
    exact measurable_measure_prodMk_left hB
  have fub (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
      (∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' S)) = volume S := by
    change _ = ((volume : Measure ℝ).prod volume) S
    rw [Measure.prod_apply hS]
  calc
    _ ≤ ∫⁻ t : ℝ in Icc 0 1, volume (row t) + volume (col t) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1))] with t ht
      exact slice t ht
    _ ≤ ∫⁻ t : ℝ, volume (row t) + volume (col t) :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [lintegral_add_left hrow]
      exact congrArg₂ (· + ·) (fub B hB) (fub C hC)

private noncomputable def twoRail_loss (E t : ℝ) : ℝ :=
  max 0 (((1-t)*t-E) / max t (1-t))

private theorem twoRail_width_pos (t : ℝ) : 0 < max t (1-t) := by
  linarith [le_max_left t (1-t), le_max_right t (1-t)]

private theorem twoRail_loss_continuous (E : ℝ) : Continuous (twoRail_loss E) := by
  have h : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id
  have hd : Continuous (fun t : ℝ => max t (1-t)) := continuous_id.max h
  have hn : Continuous (fun t : ℝ => (1-t)*t-E) :=
    (h.mul continuous_id).sub continuous_const
  have hz : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  exact hz.max (hn.div hd fun t => (twoRail_width_pos t).ne')

private theorem twoRail_quad (a b c d e : ℝ) :
    (∫ t : ℝ in a..b, c+d*t^1+e*t^2) =
      (b-a)*c+d*(b^2-a^2)/2+e*(b^3-a^3)/3 := by
  simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
     intervalIntegral.integral_const, smul_eq_mul, integral_pow] <;> norm_num <;> ring

theorem twoRail_scalar_repair_price (E : ℝ) (hE : 0 ≤ E) :
    1/4 ≤ (∫ t : ℝ in 0..1, twoRail_loss E t) + (7/5)*E := by
  let W (t : ℝ) := max t (1-t)
  let Q (x : ℝ) := 22/5 - (156/25)*x + (72/25)*x^2
  have hQ (t : ℝ) : 1 ≤ Q (W t) * W t := by
    have hw : 0 ≤ 2*W t-1 := by
      dsimp [W]
      linarith [le_max_left t (1-t), le_max_right t (1-t)]
    dsimp only [Q]
    nlinarith only [mul_nonneg hw (sq_nonneg (6*W t-5))]
  have low (t : ℝ) : min t (1-t) - E*Q (W t) ≤ twoRail_loss E t := by
    have hm : min t (1-t) * W t = (1-t)*t := by
      rcases le_total t (1-t) with h | h
      · simp only [W, min_eq_left h, max_eq_right h, mul_comm]
      · simp only [W, min_eq_right h, max_eq_left h]
    apply le_trans _ (le_max_right 0 _)
    apply (le_div_iff₀ (twoRail_width_pos t)).2
    change (min t (1-t) - E*Q (W t)) * W t ≤ _
    rw [sub_mul, hm]
    nlinarith only [mul_le_mul_of_nonneg_left (hQ t) hE]
  let L (t : ℝ) := -(26/25)*E+(1-(12/25)*E)*t^1+(-(72/25)*E)*t^2
  let R (t : ℝ) := 1-(22/5)*E+(-1+(156/25)*E)*t^1+(-(72/25)*E)*t^2
  have hL : Continuous L := by dsimp [L]; fun_prop
  have hR : Continuous R := by dsimp [R]; fun_prop
  have hF := twoRail_loss_continuous E
  have H₁ : (∫ t : ℝ in 0..(1/2), L t) ≤ ∫ t : ℝ in 0..(1/2), twoRail_loss E t := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (hL.intervalIntegrable _ _) (hF.intervalIntegrable _ _)
    intro t ht
    have ht' : t ≤ 1-t := by linarith [ht.2]
    calc
      L t = t - E*Q (1-t) := by dsimp [L,Q]; ring
      _ ≤ _ := by simpa only [W, min_eq_left ht', max_eq_right ht'] using low t
  have H₂ : (∫ t : ℝ in (1/2)..1, R t) ≤ ∫ t : ℝ in (1/2)..1, twoRail_loss E t := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (hR.intervalIntegrable _ _) (hF.intervalIntegrable _ _)
    intro t ht
    have ht' : 1-t ≤ t := by linarith [ht.1]
    calc
      R t = (1-t) - E*Q t := by dsimp [R,Q]; ring
      _ ≤ _ := by simpa only [W, min_eq_right ht', max_eq_left ht'] using low t
  dsimp only [L] at H₁
  dsimp only [R] at H₂
  rw [twoRail_quad] at H₁ H₂
  have hI₁ : IntervalIntegrable (twoRail_loss E) volume 0 (1/2) :=
    hF.intervalIntegrable _ _
  have hI₂ : IntervalIntegrable (twoRail_loss E) volume (1/2) 1 :=
    hF.intervalIntegrable _ _
  have hadd := intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂
  linarith only [H₁,H₂,hadd]

theorem twoRail_transverse_price
    {m : ℕ} (B C : Set (ℝ × ℝ)) (D : Fin m → Set (ℝ × ℝ))
    (d : Fin m → ℝ → ℝ × ℝ)
    (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hD : ∀ i, MeasurableSet (D i))
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) (1-t),
      ∀ y ∈ Icc (0 : ℝ) t,
        (t,x) ∈ B ∨ (t,y) ∈ C ∨ ∃ i, (x,y) + d i t ∈ D i)
    (E : ℝ) (hE : 0 ≤ E) (he : ∑ i, volume (D i) = ENNReal.ofReal E) :
    ENNReal.ofReal (1/4 : ℝ) ≤ volume B + volume C + ENNReal.ofReal ((7/5)*E) := by
  have F := twoRail_loss_continuous E
  have hn (t : ℝ) : 0 ≤ twoRail_loss E t := le_max_left _ _
  have hid (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ENNReal.ofReal (twoRail_loss E t) =
        (ENNReal.ofReal (1-t) * ENNReal.ofReal t - ENNReal.ofReal E) /
          ENNReal.ofReal (max t (1-t)) := by
    let z := ((1-t)*t-E)/max t (1-t)
    have hm : ENNReal.ofReal (max 0 z) = ENNReal.ofReal z := by
      rcases le_total 0 z with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h, ENNReal.ofReal_of_nonpos h]; simp
    change ENNReal.ofReal (max 0 z) = _
    rw [hm]
    dsimp only [z]
    have hdiv : ENNReal.ofReal (((1-t)*t-E)/max t (1-t)) =
        ENNReal.ofReal ((1-t)*t-E) / ENNReal.ofReal (max t (1-t)) :=
      ENNReal.ofReal_div_of_pos (twoRail_width_pos t)
    have hsub : ENNReal.ofReal ((1-t)*t-E) =
        ENNReal.ofReal ((1-t)*t) - ENNReal.ofReal E := ENNReal.ofReal_sub _ hE
    rw [hdiv, hsub, ENNReal.ofReal_mul (sub_nonneg.mpr ht.2)]
  have hs : ENNReal.ofReal (∫ t : ℝ in 0..1, twoRail_loss E t) ≤ volume B + volume C := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc]
    rw [ofReal_integral_eq_lintegral_ofReal F.continuousOn.integrableOn_Icc
      (Filter.Eventually.of_forall hn)]
    refine le_trans ?_ (twoRail_transverse_loss_bound B C D d hB hC hD hc)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1))] with t ht
    rw [hid t ht, he]
  have hI : 0 ≤ ∫ t : ℝ in 0..1, twoRail_loss E t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_nonneg hn
  refine (ENNReal.ofReal_le_ofReal (twoRail_scalar_repair_price E hE)).trans ?_
  rw [ENNReal.ofReal_add hI (by positivity)]
  exact add_le_add hs le_rfl

theorem twoRail_deficit_slope_moment
    {m : ℕ} (B C : Set (ℝ × ℝ)) (D : Fin m → Set (ℝ × ℝ))
    (p q : Fin m → ℝ)
    (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hD : ∀ i, MeasurableSet (D i))
    (hfB : volume B ≠ ⊤) (hfC : volume C ≠ ⊤) (hfD : ∀ i, volume (D i) ≠ ⊤)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) (1-t),
      ∀ y ∈ Icc (0 : ℝ) t,
        (t,x) ∈ B ∨ (t,y) ∈ C ∨
          ∃ i, (x,y) + ((1/2-p i)*t, -(1/2+q i)*t) ∈ D i)
    (hcheap : (volume B).toReal + (volume C).toReal +
      (∑ i, (volume (D i)).toReal / Real.sqrt (1/2 + ((p i)^2+(q i)^2))) < 1/4) :
    (1/98 : ℝ) * (∑ i, (volume (D i)).toReal) <
      ∑ i, (volume (D i)).toReal * ((p i)^2+(q i)^2) := by
  classical
  let w (i : Fin m) : ℝ := (volume (D i)).toReal
  let s (i : Fin m) : ℝ := (p i)^2+(q i)^2
  have hw (i : Fin m) : 0 ≤ w i := ENNReal.toReal_nonneg
  have hW : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  have he : ∑ i, volume (D i) = ENNReal.ofReal (∑ i, w i) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    · exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hfD i)).symm
    · exact fun i _ => hw i
  have H := twoRail_transverse_price B C D
    (fun i t => ((1/2-p i)*t, -(1/2+q i)*t)) hB hC hD hc _ hW he
  have hBC : 0 ≤ (volume B).toReal + (volume C).toReal :=
    add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hscale : 0 ≤ (7/5 : ℝ)*(∑ i, w i) :=
    mul_nonneg (by norm_num) hW
  have henc : ENNReal.ofReal ((volume B).toReal + (volume C).toReal +
      (7/5)*(∑ i, w i)) =
      volume B + volume C + ENNReal.ofReal ((7/5)*(∑ i, w i)) := by
    rw [ENNReal.ofReal_add hBC hscale,
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hfB, ENNReal.ofReal_toReal hfC]
  rw [← henc] at H
  have HR := ENNReal.toReal_mono (by simp) H
  rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/4),
    ENNReal.toReal_ofReal (add_nonneg hBC hscale)] at HR
  have tangent (i : Fin m) :
      (7/5)*w i - (343/250)*(w i*s i - (1/98)*w i) ≤
        w i / Real.sqrt (1/2 + s i) := by
    let l := Real.sqrt (1/2 + s i)
    have hp : 0 < (1/2 : ℝ) + s i := by dsimp only [s]; positivity
    have hl : 0 < l := Real.sqrt_pos.mpr hp
    have hl2 : l^2 = 1/2 + s i := Real.sq_sqrt hp.le
    have ht : 7/5 - (343/250)*(s i - 1/98) ≤ 1/l := by
      apply (le_div_iff₀ hl).2
      have hpos : 0 ≤ l+10/7 := by linarith only [hl]
      have heq : s i = l^2-1/2 := by linarith only [hl2]
      rw [heq]
      nlinarith only [mul_nonneg (sq_nonneg (l-5/7)) hpos]
    calc
      _ = w i * (7/5 - (343/250)*(s i - 1/98)) := by ring
      _ ≤ w i * (1/l) := mul_le_mul_of_nonneg_left ht (hw i)
      _ = _ := by simp only [l, div_eq_mul_inv, one_mul]
  have HS := Finset.sum_le_sum (s := Finset.univ) fun i _ => tangent i
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at HS
  change (volume B).toReal + (volume C).toReal +
    (∑ i, w i / Real.sqrt (1/2 + s i)) < 1/4 at hcheap
  change (1/98)*(∑ i, w i) < ∑ i, w i*s i
  linarith only [HR, HS, hcheap]
```
