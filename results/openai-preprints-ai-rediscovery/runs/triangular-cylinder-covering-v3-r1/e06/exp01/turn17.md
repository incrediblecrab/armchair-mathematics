```lean
open scoped ENNReal

theorem twoBand_sweep_price
    (ρ : ℝ → (ℝ × ℝ) → ℝ≥0∞) (hρ : Measurable (Function.uncurry ρ))
    (v : ℝ × ℝ) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (c : ℝ≥0∞)
    (hcap : ∀ a ∈ B, (∫⁻ t : ℝ, ρ t (a + t • v)) ≤ c) :
    (∫⁻ t : ℝ, ∫⁻ z : ℝ × ℝ,
      B.indicator (fun _ => (1 : ℝ≥0∞)) (z - t • v) * ρ t z) ≤ c * volume B := by
  let χ := B.indicator (fun _ => (1 : ℝ≥0∞))
  have hχ : Measurable χ := measurable_const.indicator hB
  have ht (t : ℝ) : (∫⁻ z : ℝ × ℝ, χ (z - t • v) * ρ t z) =
      ∫⁻ a : ℝ × ℝ, χ a * ρ t (a + t • v) := by
    rw [← lintegral_add_right_eq_self (μ := volume)
      (fun z : ℝ × ℝ => χ (z - t • v) * ρ t z) (t • v)]
    simp only [add_sub_cancel_right]
  have hT : Measurable (fun z : ℝ × (ℝ × ℝ) => (z.1, z.2 + z.1 • v)) := by fun_prop
  have hm : Measurable (fun z : ℝ × (ℝ × ℝ) => ρ z.1 (z.2 + z.1 • v)) :=
    hρ.comp hT
  have hm' : Measurable (fun z : ℝ × (ℝ × ℝ) => χ z.2 * ρ z.1 (z.2 + z.1 • v)) :=
    (hχ.comp measurable_snd).mul hm
  change (∫⁻ t : ℝ, ∫⁻ z : ℝ × ℝ, χ (z - t • v) * ρ t z) ≤ _
  simp_rw [ht]
  rw [lintegral_lintegral_swap (show AEMeasurable
    (Function.uncurry (fun (t : ℝ) (a : ℝ × ℝ) => χ a * ρ t (a + t • v))) _ from
      hm'.aemeasurable)]
  calc
    _ ≤ ∫⁻ a : ℝ × ℝ, B.indicator (fun _ => c) a := by
      apply lintegral_mono
      intro a
      by_cases ha : a ∈ B
      · simpa only [χ, indicator_of_mem ha, one_mul] using hcap a ha
      · simp [χ,ha]
    _ = _ := by rw [lintegral_indicator hB]; simp

theorem twoBand_menu_sweep_price {n : ℕ}
    (ρ : ℝ → (ℝ × ℝ) → ℝ≥0∞) (hρ : Measurable (Function.uncurry ρ))
    (v : Fin n → ℝ × ℝ) (B : Fin n → Set (ℝ × ℝ))
    (hB : ∀ i, MeasurableSet (B i)) (c : Fin n → ℝ≥0∞)
    (hcap : ∀ i, ∀ a ∈ B i, (∫⁻ t : ℝ, ρ t (a + t • v i)) ≤ c i)
    (saving : ℝ → ℝ≥0∞)
    (hcharge : ∀ t, saving t ≤ ∑ i : Fin n, ∫⁻ z : ℝ × ℝ,
      (B i).indicator (fun _ => (1 : ℝ≥0∞)) (z - t • v i) * ρ t z) :
    (∫⁻ t : ℝ, saving t) ≤ ∑ i : Fin n, c i * volume (B i) := by
  let load (i : Fin n) (t : ℝ) := ∫⁻ z : ℝ × ℝ,
    (B i).indicator (fun _ => (1 : ℝ≥0∞)) (z - t • v i) * ρ t z
  have hm (i : Fin n) : Measurable (load i) := by
    let χ := (B i).indicator (fun _ => (1 : ℝ≥0∞))
    have hχ : Measurable χ := measurable_const.indicator (hB i)
    have hT : Measurable (fun z : ℝ × (ℝ × ℝ) => z.2 - z.1 • v i) := by fun_prop
    have H : Measurable (fun z : ℝ × (ℝ × ℝ) => χ (z.2-z.1 • v i) * ρ z.1 z.2) :=
      (hχ.comp hT).mul hρ
    exact H.lintegral_prod_right' (ν := volume)
  calc
    _ ≤ ∫⁻ t : ℝ, ∑ i : Fin n, load i t := lintegral_mono hcharge
    _ = ∑ i : Fin n, ∫⁻ t : ℝ, load i t := by
      rw [lintegral_finsetSum]
      exact fun i _ => hm i
    _ ≤ _ := Finset.sum_le_sum fun i _ => twoBand_sweep_price ρ hρ (v i) (B i) (hB i) (c i)
      (hcap i)
```
