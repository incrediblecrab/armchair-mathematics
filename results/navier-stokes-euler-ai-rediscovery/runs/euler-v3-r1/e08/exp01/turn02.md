```lean
namespace AncientAxis

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem rescaled_angular_momentum {l : ℝ} (hl : 0 < l)
    (c y w : X) (hc₀ : c 0 = 0) (hc₁ : c 1 = 0) :
    CircleCascade.axial y (l ^ ((3 : ℝ) / 5) • w) =
      l ^ ((1 : ℝ) / 5) *
        CircleCascade.axial (c + l ^ ((2 : ℝ) / 5) • y) w := by
  have hpow : l ^ ((3 : ℝ) / 5) =
      l ^ ((1 : ℝ) / 5) * l ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_add hl]
    norm_num
  change y 0 * (l ^ ((3 : ℝ) / 5) * w 1) -
      y 1 * (l ^ ((3 : ℝ) / 5) * w 0) =
    l ^ ((1 : ℝ) / 5) * ((c 0 + l ^ ((2 : ℝ) / 5) * y 0) * w 1 -
      (c 1 + l ^ ((2 : ℝ) / 5) * y 1) * w 0)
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

theorem ancestor_volume_budget {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {S : Set Y} (hS : MeasurableSet S)
    {D : Y → ℝ} {d L R E M δ : ℝ} (hL : d < L)
    (hD : Integrable (fun x => D x ^ 2) μ)
    (hact : (∫ x, D x ^ 2 ∂μ) ≤ E * (R - 1) ^ 2)
    (hexit : ∀ x ∉ S, L - d ≤ D x)
    (htube : μ.real S ≤ 2 * Real.pi * L * (M / (δ * R)) ^ 2) :
    μ.real univ ≤ E * (R - 1) ^ 2 / (L - d) ^ 2 +
      2 * Real.pi * L * (M / (δ * R)) ^ 2 := by
  classical
  let k := ((L - d) ^ 2)⁻¹
  have hpos : 0 < (L - d) ^ 2 := sq_pos_of_pos (sub_pos.mpr hL)
  have hk : 0 ≤ k := inv_nonneg.mpr hpos.le
  let f := S.indicator (fun _ : Y => (1 : ℝ))
  have hf : Integrable f μ := (integrable_const (1 : ℝ)).indicator hS
  have hmaj (x : Y) : (1 : ℝ) ≤ k * D x ^ 2 + f x := by
    by_cases hx : x ∈ S
    · simp only [f, indicator_of_mem hx]
      linarith only [mul_nonneg hk (sq_nonneg (D x))]
    · simp only [f, indicator_of_notMem hx, add_zero]
      have hsq := pow_le_pow_left₀ (sub_pos.mpr hL).le (hexit x hx) 2
      have h := (le_div_iff₀ hpos).2 (by simpa using hsq : 1 * (L - d) ^ 2 ≤ D x ^ 2)
      simpa only [k, div_eq_mul_inv, mul_comm] using h
  have hi := integral_mono (μ := μ) (integrable_const (1 : ℝ))
    ((hD.const_mul k).add hf) hmaj
  have hfi : (∫ x, f x ∂μ) = μ.real S := by
    simp [f, integral_indicator hS]
  rw [integral_add (hD.const_mul k) hf, integral_const_mul, hfi] at hi
  simp only [integral_const, smul_eq_mul, mul_one] at hi
  calc
    μ.real univ ≤ k * (∫ x, D x ^ 2 ∂μ) + μ.real S := hi
    _ ≤ k * (E * (R - 1) ^ 2) + 2 * Real.pi * L * (M / (δ * R)) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hact hk) htube
    _ = _ := by rw [div_eq_mul_inv (E * _)]; dsimp [k]; ring

end AncientAxis
```
