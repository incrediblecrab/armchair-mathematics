```lean
-- Translate the two slice intervals independently to start at zero.
-- On the resulting common diagonal, the two footprint coordinates drift
-- at speeds p+1/2 and q-1/2. No disjointness of the footprints is needed.
theorem twoFoot_diagonal_charge {A B I U₁ V₁ U₂ V₂ : Set ℝ}
    (hB : MeasurableSet B) (hAin : A ⊆ I) (hBin : B ⊆ I)
    (hc : ∀ x ∈ A, ∀ y ∈ B,
      (x ∈ U₁ ∧ y ∈ V₁) ∨ (x ∈ U₂ ∧ y ∈ V₂)) :
    volume A + volume B ≤ volume I + (volume (U₁ ∩ V₁) + volume (U₂ ∩ V₂)) := by
  have hd : A ∩ B ⊆ (U₁ ∩ V₁) ∪ (U₂ ∩ V₂) :=
    fun x hx => hc x hx.1 x hx.2
  calc
    _ = volume (A ∪ B) + volume (A ∩ B) := by
      symm
      first | exact measure_union_add_inter A hB | exact?
    _ ≤ volume I + volume ((U₁ ∩ V₁) ∪ (U₂ ∩ V₂)) :=
      add_le_add (measure_mono (union_subset hAin hBin)) (measure_mono hd)
    _ ≤ _ := add_le_add le_rfl (measure_union_le _ _)

-- Changing the two endpoint orientations independently changes p,q to
-- signed p,q. This is the exact single-diagonal full-price criterion.
theorem twoFoot_diagonal_price_iff (p q : ℝ) :
    Real.sqrt (1/2 + p^2 + q^2) ≤ |1+p-q| ↔ 3/4 ≤ (1+p)*(1-q) := by
  rw [Real.sqrt_le_iff]
  constructor
  · rintro ⟨_, h⟩
    rw [sq_abs] at h
    linarith only [h]
  · intro h
    refine ⟨abs_nonneg _, ?_⟩
    rw [sq_abs]
    linarith only [h]

theorem twoFoot_boundary_tracking_certificate {p q : ℝ}
    (hp : 1/2 ≤ p) (hq : q ≤ 1/2) :
    Real.sqrt (1/2 + p^2 + q^2) ≤ |1+p-q| := by
  apply (twoFoot_diagonal_price_iff p q).2
  have h := mul_le_mul (show (3:ℝ)/2 ≤ 1+p by linarith)
    (show (1:ℝ)/2 ≤ 1-q by linarith) (by norm_num) (by linarith)
  linarith only [h]

#check Measure.addHaar_preimage_linearMap
#check Real.map_linearMap_volume_pi_eq_smul_volume_pi
#check Real.volume_pi_Icc
#check MeasureTheory.volume_pi
#check MeasureTheory.lintegral_prod
#check MeasureTheory.measure_prod
#check Real.map_volume_mul_left
#check MeasureTheory.Measure.prod_apply
```
