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
    have hT (i : Fin m) : volume (T i) = volume (D i) := by
      change volume ((fun z : ℝ × ℝ => z + d i t) ⁻¹' D i) = _
      first
      | exact (measurePreserving_add_right volume (d i t)).measure_preimage
          (hD i).nullMeasurableSet
      | exact (measurePreserving_add_right (μ := volume) (d i t)).measure_preimage
          (hD i).nullMeasurableSet
      | simp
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
      _ ≤ W * W⁻¹ := mul_le_mul_of_nonneg_right hv (zero_le _)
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
        mul_le_mul_of_nonneg_right (tsub_le_iff_right.mpr hbudget) (zero_le _)
      _ = volume (row t) * (ENNReal.ofReal t * W⁻¹) +
            volume (col t) * (ENNReal.ofReal (1-t) * W⁻¹) := by rw [add_mul]; ac_rfl
      _ ≤ volume (row t) * 1 + volume (col t) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ (zero_le _))
          (mul_le_mul_of_nonneg_left h₂ (zero_le _))
      _ = _ := by simp
  have hrow : Measurable (fun t : ℝ => volume (row t)) := by
    dsimp only [row]
    first
    | exact measurable_measure_prodMk_left hB
    | exact measurable_measure_prodMk_right hB
    | exact?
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
```
