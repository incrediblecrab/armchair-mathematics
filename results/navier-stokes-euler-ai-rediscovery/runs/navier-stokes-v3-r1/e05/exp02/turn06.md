```lean
namespace DyadicRestart

open Set MeasureTheory Filter Function
open scoped ENNReal

def band (R : ℝ) (j : ℕ) : Set ℝ := Ioc (R * 2^j) (R * 2^(j+1))

private theorem radii_strict {R : ℝ} (hR : 0 < R) :
    StrictMono (fun j : ℕ => R * 2^j) := by
  apply strictMono_nat_of_lt_succ
  intro j
  apply mul_lt_mul_of_pos_left _ hR
  rw [pow_succ]
  linarith [show 0 < (2 : ℝ)^j by positivity]

private theorem radius_ge {R : ℝ} (hR : 0 < R) (j : ℕ) : R ≤ R * 2^j := by
  simpa using (radii_strict hR).monotone (Nat.zero_le j)

theorem bands_disjoint {R : ℝ} (hR : 0 < R) : Pairwise (Disjoint on band R) := by
  have aux (i j : ℕ) (h : i < j) : Disjoint (band R i) (band R j) := by
    apply Set.disjoint_left.mpr
    intro y hi hj
    exact (not_lt_of_ge (hi.2.trans ((radii_strict hR).monotone h))) hj.1
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux i j h
  · exact (aux j i h).symm

theorem bands_cover {R : ℝ} (hR : 0 < R) : (⋃ j : ℕ, band R j) = Ioi R := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact (radius_ge hR j).trans_lt hj.1
  · intro hy
    change R < y at hy
    obtain ⟨k, hk⟩ := exists_pow_gt (y / R) (show (1 : ℝ) < 2 by norm_num)
    have hex : ∃ j : ℕ, y ≤ R * 2^j := by
      exact ⟨k, by simpa [mul_comm] using ((div_lt_iff₀ hR).mp hk).le⟩
    have hn := Nat.find_spec hex
    cases he : Nat.find hex with
    | zero =>
      rw [he] at hn
      simp only [pow_zero, mul_one] at hn
      exact (not_lt_of_ge hn hy).elim
    | succ j =>
      apply mem_iUnion.mpr
      refine ⟨j, ?_, ?_⟩
      · exact lt_of_not_ge (Nat.find_min hex (show j < Nat.find hex by omega))
      · simpa only [he] using hn

theorem spectral_shell_sum {R : ℝ} (hR : 0 < R) {μ : Measure ℝ} {w : ℝ → ℝ}
    (hw : IntegrableOn w (Ioi R) μ) :
    HasSum (fun j => ∫ y in band R j, w y ∂μ) (∫ y in Ioi R, w y ∂μ) := by
  rw [← bands_cover hR] at hw ⊢
  have hm : ∀ j, MeasurableSet (band R j) := fun _ => measurableSet_Ioc
  have hd := bands_disjoint hR
  first
  | exact hasSum_integral_iUnion hm hd hw
  | exact hasSum_integral_iUnion hd hm hw
  | exact?

theorem spectral_majorant {R : ℝ} (hR : 0 < R) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {w : ℝ → ℝ} (hw : IntegrableOn w (Ioi R) μ) (ha : AntitoneOn w (Ici R))
    (hn : ∀ y ≥ R, 0 ≤ w y) :
    Summable (fun j : ℕ => μ.real (band R j) * w (R * 2^j)) ∧
    (∫ y in Ioi R, w y ∂μ) ≤ ∑' j : ℕ, μ.real (band R j) * w (R * 2^j) := by
  have hm : Summable (fun j => μ.real (band R j)) := by
    simpa [smul_eq_mul] using
      (spectral_shell_sum hR (integrable_const (1 : ℝ) (μ := μ)).integrableOn).summable
  have hs : Summable (fun j : ℕ => μ.real (band R j) * w (R * 2^j)) := by
    apply Summable.of_nonneg_of_le _ _ (hm.mul_right (w R))
    · intro j
      exact mul_nonneg (by positivity) (hn _ (radius_ge hR j))
    · intro j
      exact mul_le_mul_of_nonneg_left
        (ha (le_refl R) (radius_ge hR j) (radius_ge hR j)) (by positivity)
  refine ⟨hs, ?_⟩
  have hsum := spectral_shell_sum hR hw
  rw [← hsum.tsum_eq]
  apply hsum.summable.tsum_le_tsum _ hs
  intro j
  have hsub : band R j ⊆ Ioi R := fun y hy => (radius_ge hR j).trans_lt hy.1
  have hle : ∀ᵐ y ∂μ.restrict (band R j), w y ≤ w (R * 2^j) := by
    filter_upwards [ae_restrict_mem (μ := μ) (show MeasurableSet (band R j) from
      measurableSet_Ioc)] with y hy
    exact ha (radius_ge hR j) (hsub hy).le hy.1.le
  simpa [smul_eq_mul] using
    (integral_mono_ae (hw.mono_set hsub) (integrable_const (w (R*2^j))) hle)

theorem spectral_weight_shell {R : ℝ} (hR : 0 < R) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hw : IntegrableOn (fun y : ℝ => y⁻¹) (Ioi R) μ) (j : ℕ) :
    μ.real (band R j) / (R*2^j) ≤ 2 * ∫ y in band R j, y⁻¹ ∂μ := by
  have hr : 0 < R * 2^j := hR.trans_le (radius_ge hR j)
  have hsub : band R j ⊆ Ioi R := fun y hy => (radius_ge hR j).trans_lt hy.1
  have hle : ∀ᵐ y ∂μ.restrict (band R j), 1 / (2*(R*2^j)) ≤ y⁻¹ := by
    filter_upwards [ae_restrict_mem (μ := μ) (show MeasurableSet (band R j) from
      measurableSet_Ioc)] with y hy
    rw [← one_div y]
    apply one_div_le_one_div_of_le (hr.trans hy.1)
    simpa only [pow_succ, ← mul_assoc, mul_comm 2 (R*2^j)] using hy.2
  calc
    μ.real (band R j) / (R*2^j) =
        2 * (∫ _y : ℝ in band R j, 1 / (2*(R*2^j)) ∂μ) := by
      simp only [setIntegral_const, smul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (integral_mono_ae (integrable_const _) (hw.mono_set hsub) hle) (by norm_num)

end DyadicRestart
```
