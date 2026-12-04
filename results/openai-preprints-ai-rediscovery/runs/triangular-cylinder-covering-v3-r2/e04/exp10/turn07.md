```lean
open scoped ENNReal

theorem latticeShift_fractional_packing
    {X L : Type*} [Fintype X] [Fintype L] [DecidableEq L]
    (hits : X → L → Prop) [DecidableRel hits]
    (selected : Finset L) (weight : X → ℕ) (cap : L → ℕ)
    (hcover : ∀ x, ∃ l ∈ selected, hits x l)
    (hcap : ∀ l ∈ selected, ∑ x : X, (if hits x l then weight x else 0) ≤ cap l) :
    ∑ x : X, weight x ≤ ∑ l ∈ selected, cap l := by
  calc
    _ ≤ ∑ x : X, ∑ l ∈ selected, (if hits x l then weight x else 0) := by
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨l, hl, hh⟩ := hcover x
      calc
        weight x = (if hits x l then weight x else 0) := (if_pos hh).symm
        _ ≤ _ := Finset.single_le_sum (f := fun l => if hits x l then weight x else 0)
          (fun _ _ => Nat.zero_le _) hl
    _ = _ := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum hcap

theorem latticeShift_periodized_count
    {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [AddGroup G] [Countable G] [AddAction G Y] [MeasurableConstVAdd G Y]
    {ν : Measure X} {μ : Measure Y} [VAddInvariantMeasure G Y μ]
    {F B : Set Y} (hF : IsAddFundamentalDomain G F μ) (hB : MeasurableSet B)
    {shift : X → Y} (hshift : MeasurePreserving shift ν (μ.restrict F)) :
    (∫⁻ x, ∑' g : G, B.indicator (fun _ => (1 : ℝ≥0∞)) (-g +ᵥ shift x) ∂ν) = μ B := by
  let f : Y → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hB
  have hm (g : G) : Measurable (fun y : Y => f (-g +ᵥ y)) := by
    apply hf.comp
    first | exact measurable_const_vadd (-g) | fun_prop
  have hsum : Measurable (fun y : Y => ∑' g : G, f (-g +ᵥ y)) := by
    first | exact Measurable.ennreal_tsum hm | exact Measurable.tsum hm | fun_prop
  calc
    _ = ∫⁻ y in F, ∑' g : G, f (-g +ᵥ y) ∂μ := hshift.lintegral_comp hsum
    _ = ∑' g : G, ∫⁻ y in F, f (-g +ᵥ y) ∂μ :=
      lintegral_tsum (fun g => (hm g).aemeasurable)
    _ = ∫⁻ y, f y ∂μ := (hF.lintegral_eq_tsum' f).symm
    _ = μ B := by simp [f, lintegral_indicator hB]

theorem latticeShift_n8_integer_cut (a b T : ℕ)
    (h : (T = 120 ∧ 11879999691 ≤ (99*a + 140*b)*1000000) ∨
         (T = 128 ∧ 639120885 ≤ (5*a + 7*b)*1000000) ∨
         (T = 128 ∧ 12671999680 ≤ (99*a + 140*b)*1000000) ∨
         (T = 136 ∧ 13463999668 ≤ (99*a + 140*b)*1000000) ∨
         (T = 98 ∧ 9701999780 ≤ (99*a + 140*b)*1000000)) :
    (T : ℝ) ≤ (a : ℝ) + Real.sqrt 2 * (b : ℝ) := by
  have hc : 99*T ≤ 99*a + 140*b := by
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> omega
  have hr : 99*(T : ℝ) ≤ 99*(a : ℝ) + 140*(b : ℝ) := by exact_mod_cast hc
  have hs : (140 / 99 : ℝ) ≤ Real.sqrt 2 := by
    first
    | exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    | by_contra! hh
      have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg 2) hh
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hb : (0 : ℝ) ≤ b := by positivity
  linarith only [hr, mul_le_mul_of_nonneg_right hs hb]
```
