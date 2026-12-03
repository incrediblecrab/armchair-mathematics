```lean
namespace Viscosity

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev H : Set (X × ℝ) := Set.univ ×ˢ Set.Ici 0

noncomputable def timeMap (a : ℝ) : (X × ℝ) →L[ℝ] (X × ℝ) :=
  (ContinuousLinearMap.fst ℝ X ℝ).prod (a • ContinuousLinearMap.snd ℝ X ℝ)

@[simp] theorem timeMap_apply (a : ℝ) (z : X × ℝ) :
    timeMap a z = (z.1, a * z.2) := rfl

theorem maps_timeMap {a : ℝ} (ha : 0 ≤ a) : Set.MapsTo (timeMap a) H H := by
  intro z hz
  exact ⟨Set.mem_univ _, mul_nonneg ha hz.2⟩

theorem uniqueH : UniqueDiffOn ℝ H :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici (0 : ℝ))

theorem timeMap_norm_le (a : ℝ) : ‖timeMap a‖ ≤ max 1 ‖a‖ := by
  have hM : (0 : ℝ) ≤ max 1 ‖a‖ := zero_le_one.trans (le_max_left _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro z
  change max ‖z.1‖ ‖a * z.2‖ ≤ max 1 ‖a‖ * max ‖z.1‖ ‖z.2‖
  rw [norm_mul]
  apply max_le
  · calc
      ‖z.1‖ = 1 * ‖z.1‖ := (one_mul _).symm
      _ ≤ _ := mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) hM
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) hM

theorem reweight {ν r s K C : ℝ} (hν : 0 < ν) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hC : 0 ≤ C) :
    C / (1 + r + s / ν) ^ (max K 0) ≤
      (C * (max 1 ν) ^ (max K 0)) / (1 + r + s) ^ K := by
  have hA : 0 ≤ 1 + r + s / ν := by positivity
  have hM : 0 ≤ max 1 ν := zero_le_one.trans (le_max_left _ _)
  have hbase : 1 + r + s ≤ max 1 ν * (1 + r + s / ν) := by
    calc
      1 + r + s = 1 * (1 + r) + ν * (s / ν) := by field_simp [ne_of_gt hν] <;> ring
      _ ≤ max 1 ν * (1 + r) + max 1 ν * (s / ν) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hs hν.le))
      _ = _ := by ring
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by positivity) _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  calc
    (1 + r + s) ^ K ≤ (1 + r + s) ^ (max K 0) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
    _ ≤ (max 1 ν * (1 + r + s / ν)) ^ (max K 0) :=
      Real.rpow_le_rpow (by positivity) hbase (le_max_right _ _)
    _ = _ := Real.mul_rpow hM hA

#find iteratedFDerivWithin _ _ _ _ _ = ContinuousMultilinearMap.compContinuousLinearMap _ _
#find ‖ContinuousMultilinearMap.compContinuousLinearMap _ _‖ ≤ _
#find iteratedFDerivWithin ℝ _ _ _ _ = (_ : ℝ) • _
#find iteratedFDeriv ℝ _ _ _ = (_ : ℝ) • _

end Viscosity
```
