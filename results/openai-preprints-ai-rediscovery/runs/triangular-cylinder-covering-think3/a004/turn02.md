```lean
open scoped ENNReal

theorem opposite_edge_transverse_repair_price
    {m : ℕ} (X Y : Set (ℝ × ℝ)) (B : Fin m → Set (ℝ × ℝ))
    (v : Fin m → ℝ × ℝ)
    (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hB : ∀ i, MeasurableSet (B i))
    (hcov : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) (1-t),
      ∀ y ∈ Icc (0 : ℝ) t,
        (t,x) ∈ X ∨ (t,y) ∈ Y ∨ ∃ i, (x,y) - t • v i ∈ B i) :
    (1/4 : ℝ≥0∞) ≤ volume X + volume Y +
      ∫⁻ t : ℝ in Icc (0 : ℝ) 1,
        min (ENNReal.ofReal (min t (1-t)))
          ((∑ i, volume (B i)) / ENNReal.ofReal (max t (1-t))) := by
  classical
  let Q := ∑ i, volume (B i)
  let narrow (t : ℝ) := ENNReal.ofReal (min t (1-t))
  let broad (t : ℝ) := ENNReal.ofReal (max t (1-t))
  let price (t : ℝ) := min (narrow t) (Q / broad t)
  let sec (S : Set (ℝ × ℝ)) (t : ℝ) := Prod.mk t ⁻¹' S
  have rect (A C : Set ℝ) :
      volume (A ×ˢ C) = volume A * volume C := by
    change (volume.prod volume) (A ×ˢ C) = _
    simp
  have slice (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      narrow t ≤ volume (sec X t) + volume (sec Y t) + price t := by
    let I := Icc (0 : ℝ) (1-t)
    let J := Icc (0 : ℝ) t
    let Z (i : Fin m) := (fun p : ℝ × ℝ => p - t • v i) ⁻¹' B i
    have hz (i : Fin m) : volume (Z i) = volume (B i) := by
      change volume ((fun p : ℝ × ℝ => p - t • v i) ⁻¹' B i) = _
      simp only [sub_eq_add_neg]
      exact (measurePreserving_add_right volume (-(t • v i))).measure_preimage
        (hB i).nullMeasurableSet
    have hsub : I ×ˢ J ⊆
        ((sec X t ×ˢ J) ∪ (I ×ˢ sec Y t)) ∪ (⋃ i, Z i) := by
      rintro ⟨x,y⟩ hxy
      rcases hcov t ht x hxy.1 y hxy.2 with hx | hy | ⟨i, hi⟩
      · exact Or.inl (Or.inl ⟨hx,hxy.2⟩)
      · exact Or.inl (Or.inr ⟨hxy.1,hy⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨i,hi⟩)
    have hraw :
        ENNReal.ofReal (1-t) * ENNReal.ofReal t ≤
          volume (sec X t) * ENNReal.ofReal t +
          volume (sec Y t) * ENNReal.ofReal (1-t) + Q := by
      calc
        _ = volume (I ×ˢ J) := by
          rw [rect]
          simp only [I, J, Real.volume_Icc, sub_zero]
        _ ≤ _ := measure_mono hsub
        _ ≤ volume ((sec X t ×ˢ J) ∪ (I ×ˢ sec Y t)) +
            volume (⋃ i, Z i) := measure_union_le _ _
        _ ≤ (volume (sec X t ×ˢ J) + volume (I ×ˢ sec Y t)) +
            ∑ i, volume (Z i) := by
          apply add_le_add (measure_union_le _ _)
          simpa only [tsum_fintype] using (measure_iUnion_le (μ := volume) Z)
        _ = _ := by
          simp only [rect,I,J,Real.volume_Icc,sub_zero,hz,Q] <;> ac_rfl
    have hm : narrow t * broad t ≤
        (volume (sec X t) + volume (sec Y t)) * broad t + Q := by
      calc
        _ = ENNReal.ofReal (1-t) * ENNReal.ofReal t := by
          change ENNReal.ofReal (min t (1-t)) * ENNReal.ofReal (max t (1-t)) = _
          rcases le_total t (1-t) with h | h
          · rw [min_eq_left h, max_eq_right h]
            exact mul_comm _ _
          · rw [min_eq_right h, max_eq_left h]
        _ ≤ _ := hraw
        _ ≤ _ := by
          rw [add_mul]
          refine add_le_add (add_le_add ?_ ?_) le_rfl
          · have h : ENNReal.ofReal t ≤ broad t :=
              ENNReal.ofReal_le_ofReal (le_max_left t (1-t))
            exact mul_le_mul le_rfl h bot_le bot_le
          · have h : ENNReal.ofReal (1-t) ≤ broad t :=
              ENNReal.ofReal_le_ofReal (le_max_right t (1-t))
            exact mul_le_mul le_rfl h bot_le bot_le
    have hp : 0 < max t (1-t) := by
      linarith [le_max_left t (1-t), le_max_right t (1-t)]
    have hc : broad t * (broad t)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    have hmul : (narrow t * broad t) * (broad t)⁻¹ ≤
        ((volume (sec X t) + volume (sec Y t)) * broad t + Q) * (broad t)⁻¹ :=
      mul_le_mul hm le_rfl bot_le bot_le
    have hd : narrow t ≤ volume (sec X t) + volume (sec Y t) + Q / broad t := by
      simpa only [add_mul,mul_assoc,hc,mul_one,div_eq_mul_inv] using hmul
    by_cases h : narrow t ≤ Q / broad t
    · rw [show price t = narrow t from min_eq_left h]
      exact le_add_of_nonneg_left bot_le
    · simpa only [price,min_eq_right (le_of_lt (lt_of_not_ge h))] using hd
  have hcont : Continuous (fun t : ℝ => min t (1-t)) :=
    continuous_id.min (continuous_const.sub continuous_id)
  have heval : (∫ t : ℝ in (0 : ℝ)..1, min t (1-t)) = 1/4 := by
    have hl : (∫ t : ℝ in (0 : ℝ)..(1/2), min t (1-t)) =
        ∫ t : ℝ in (0 : ℝ)..(1/2), t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1/2)] at ht
      exact min_eq_left (by linarith [ht.2])
    have hr : (∫ t : ℝ in (1/2 : ℝ)..1, min t (1-t)) =
        ∫ t : ℝ in (1/2 : ℝ)..1, 1-t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num : (1/2 : ℝ) ≤ 1)] at ht
      exact min_eq_right (by linarith [ht.1])
    have hid (a b : ℝ) : (∫ t : ℝ in a..b, t) = (b^2-a^2)/2 := by
      calc
        _ = ∫ t : ℝ in a..b, t^1 := by simp
        _ = _ := by rw [integral_pow] <;> norm_num
    have hsub :
        (∫ t : ℝ in (1/2 : ℝ)..1, 1-t) =
        (∫ _t : ℝ in (1/2 : ℝ)..1, (1 : ℝ)) -
        (∫ t : ℝ in (1/2 : ℝ)..1, t) :=
      intervalIntegral.integral_sub
        (show IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (1/2) 1 from
          continuous_const.intervalIntegrable _ _)
        (show IntervalIntegrable (fun t : ℝ => t) volume (1/2) 1 from
          continuous_id.intervalIntegrable _ _)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (0 : ℝ) (1/2)) (hcont.intervalIntegrable (1/2) 1),
      hl, hr, hsub, intervalIntegral.integral_const]
    norm_num [hid, smul_eq_mul]
  have hmass : (∫⁻ t : ℝ in Icc (0 : ℝ) 1, narrow t) = 1/4 := by
    have hi : IntegrableOn (fun t : ℝ => min t (1-t)) (Icc (0 : ℝ) 1) volume :=
      hcont.continuousOn.integrableOn_Icc
    have hn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (fun t : ℝ => min t (1-t)) := by
      filter_upwards [ae_restrict_mem (μ := volume)
        (show MeasurableSet (Icc (0 : ℝ) 1) from measurableSet_Icc)] with t ht
      exact le_min ht.1 (sub_nonneg.mpr ht.2)
    dsimp only [narrow]
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), heval]
    first
    | rw [ENNReal.ofReal_div_of_pos] <;> norm_num
    | norm_num [one_div, ENNReal.ofReal_inv_of_pos]
  have hmeas (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
      Measurable (fun t => volume (sec S t)) := by
    change Measurable (fun t : ℝ => volume (Prod.mk t ⁻¹' S))
    first | exact measurable_measure_prodMk_left hS | fun_prop | exact?
  have harea (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
      (∫⁻ t : ℝ, volume (sec S t)) = volume S := by
    change _ = (volume.prod volume) S
    rw [Measure.prod_apply hS]
  have hmXY : Measurable (fun t : ℝ => volume (sec X t) + volume (sec Y t)) :=
    (hmeas X hX).add (hmeas Y hY)
  change (1/4 : ℝ≥0∞) ≤ volume X + volume Y +
    ∫⁻ t : ℝ in Icc (0 : ℝ) 1, price t
  calc
    _ = ∫⁻ t : ℝ in Icc (0 : ℝ) 1, narrow t := hmass.symm
    _ ≤ ∫⁻ t : ℝ in Icc (0 : ℝ) 1,
        volume (sec X t) + volume (sec Y t) + price t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume)
        (show MeasurableSet (Icc (0 : ℝ) 1) from measurableSet_Icc)] with t ht
      exact slice t ht
    _ = (∫⁻ t : ℝ in Icc (0 : ℝ) 1, volume (sec X t) + volume (sec Y t)) +
        ∫⁻ t : ℝ in Icc (0 : ℝ) 1, price t := by
      rw [lintegral_add_left hmXY]
    _ ≤ (∫⁻ t : ℝ, volume (sec X t) + volume (sec Y t)) +
        ∫⁻ t : ℝ in Icc (0 : ℝ) 1, price t := by
      refine add_le_add ?_ le_rfl
      exact lintegral_mono' Measure.restrict_le_self (le_refl _)
    _ = _ := by rw [lintegral_add_left (hmeas X hX),harea X hX,harea Y hY]
```
