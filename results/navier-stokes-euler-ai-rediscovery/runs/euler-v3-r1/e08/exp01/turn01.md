```lean
namespace AncientAxis

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem rescaled_angular_momentum {λ : ℝ} (hλ : 0 < λ)
    (c y w : X) (hc₀ : c 0 = 0) (hc₁ : c 1 = 0) :
    CircleCascade.axial y (λ ^ ((3 : ℝ) / 5) • w) =
      λ ^ ((1 : ℝ) / 5) *
        CircleCascade.axial (c + λ ^ ((2 : ℝ) / 5) • y) w := by
  have hpow : λ ^ ((3 : ℝ) / 5) =
      λ ^ ((1 : ℝ) / 5) * λ ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_add hλ]
    norm_num
  change y 0 * (λ ^ ((3 : ℝ) / 5) * w 1) -
      y 1 * (λ ^ ((3 : ℝ) / 5) * w 0) =
    λ ^ ((1 : ℝ) / 5) * ((c 0 + λ ^ ((2 : ℝ) / 5) * y 0) * w 1 -
      (c 1 + λ ^ ((2 : ℝ) / 5) * y 1) * w 0)
  rw [hc₀, hc₁, hpow]
  ring

theorem limit_has_no_swirl {y w : X} {wₙ c : ℕ → X} {l : ℕ → ℝ} {B : ℝ}
    (hl : ∀ n, 0 < l n) (hl₀ : Filter.Tendsto l Filter.atTop (nhds 0))
    (hc₀ : ∀ n, c n 0 = 0) (hc₁ : ∀ n, c n 1 = 0)
    (hB : ∀ n, |CircleCascade.axial (c n + l n ^ ((2 : ℝ) / 5) • y) (wₙ n)| ≤ B)
    (hw : Filter.Tendsto (fun n => l n ^ ((3 : ℝ) / 5) • wₙ n)
      Filter.atTop (nhds w)) :
    CircleCascade.axial y w = 0 := by
  have coord (i : Fin 3) :
      Filter.Tendsto (fun n => (l n ^ ((3 : ℝ) / 5) • wₙ n) i)
        Filter.atTop (nhds (w i)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp hw
  have ha : Filter.Tendsto
      (fun n => CircleCascade.axial y (l n ^ ((3 : ℝ) / 5) • wₙ n))
      Filter.atTop (nhds (CircleCascade.axial y w)) :=
    (tendsto_const_nhds.mul (coord 1)).sub (tendsto_const_nhds.mul (coord 0))
  have hcont : Continuous (fun z : ℝ => z ^ ((1 : ℝ) / 5)) :=
    Real.continuous_rpow_const (by norm_num)
  have hsmall : Filter.Tendsto (fun n => l n ^ ((1 : ℝ) / 5) * B)
      Filter.atTop (nhds 0) := by
    simpa [Real.zero_rpow (by norm_num : (1 : ℝ) / 5 ≠ 0)] using
      (hcont.continuousAt.tendsto.comp hl₀).mul (tendsto_const_nhds (x := B))
  have hle : |CircleCascade.axial y w| ≤ 0 := by
    apply le_of_tendsto_of_tendsto' ha.abs hsmall
    intro n
    rw [rescaled_angular_momentum (hl n) _ _ _ (hc₀ n) (hc₁ n), abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (hl n) _)]
    exact mul_le_mul_of_nonneg_left (hB n) (Real.rpow_nonneg (hl n).le _)
  exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))

end AncientAxis
```
