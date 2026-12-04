```lean
open scoped ENNReal Classical
open Filter

private theorem motif_price_integral_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ w, ∑ i ∈ s, f i w ∂μ) = ∑ i ∈ s, ∫⁻ w, f i w ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [lintegral_add_left (hf i), ih]

theorem motif_clone_fractional_upper {Ω α : Type*} [MeasurableSpace Ω]
    {m : ℕ} (μ : Measure Ω) (F : Ω → Finset α) (B : Fin m → Set α)
    (price cap : Fin m → ℝ≥0∞) (k : ℝ≥0∞)
    (hc : ∀ᵐ w ∂μ, ∀ x ∈ F w, 1 ≤ ∑ j, if x ∈ B j then price j else 0)
    (hm : ∀ j, Measurable (fun w => (((F w).filter fun x => x ∈ B j).card : ℝ≥0∞)))
    (hb : ∀ j, k * (∫⁻ w, (((F w).filter fun x => x ∈ B j).card : ℝ≥0∞) ∂μ) ≤ cap j) :
    k * (∫⁻ w, ((F w).card : ℝ≥0∞) ∂μ) ≤ ∑ j, price j * cap j := by
  classical
  let b (j : Fin m) (w : Ω) : ℝ≥0∞ := ((F w).filter fun x => x ∈ B j).card
  have h (w : Ω) (hw : ∀ x ∈ F w, 1 ≤ ∑ j, if x ∈ B j then price j else 0) :
      ((F w).card : ℝ≥0∞) ≤ ∑ j, price j * b j w := by
    calc
      _ = ∑ _x ∈ F w, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ x ∈ F w, ∑ j, if x ∈ B j then price j else 0 := Finset.sum_le_sum hw
      _ = ∑ j, ∑ x ∈ F w, if x ∈ B j then price j else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_filter]
        simp [b, mul_comm]
  have hi : (∫⁻ w, ((F w).card : ℝ≥0∞) ∂μ) ≤ ∑ j, price j * (∫⁻ w, b j w ∂μ) := by
    calc
      _ ≤ ∫⁻ w, ∑ j, price j * b j w ∂μ :=
        lintegral_mono_ae (hc.mono fun w hw => h w hw)
      _ = _ := by
        rw [motif_price_integral_sum μ Finset.univ (fun j w => price j * b j w)
          (fun j => measurable_const.mul (hm j))]
        exact Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (hm j)
  calc
    _ ≤ k * ∑ j, price j * (∫⁻ w, b j w ∂μ) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = ∑ j, price j * (k * ∫⁻ w, b j w ∂μ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb j) (by positivity)

-- A fixed random configuration law tested against an accumulating sequence
-- of axes loses the distinct-point advantage at the limit axis. No uniform
-- size bound or moment hypothesis on the motifs is needed for this step.
theorem motif_eventually_no_merges {α β : Type*} (f : ℕ → α → β)
    (hp : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    (s : Finset α) :
    ∀ᶠ n in atTop, Set.InjOn (f n) (↑s : Set α) := by
  classical
  have hp' (x y : α) : ∀ᶠ n in atTop, f n x = f n y → x = y := by
    by_cases h : ∃ j, f j x = f j y
    · obtain ⟨j, hj⟩ := h
      filter_upwards [eventually_gt_atTop j] with n hn he
      exact hp n j (Ne.symm (Nat.ne_of_lt hn)) (Prod.ext he hj)
    · exact Eventually.of_forall fun n he => (h ⟨n, he⟩).elim
  have allmem {p : ℕ → α → Prop} (h : ∀ x ∈ s, ∀ᶠ n in atTop, p n x) :
      ∀ᶠ n in atTop, ∀ x ∈ s, p n x := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
      have h₁ := h x (Finset.mem_insert_self _ _)
      have h₂ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
      filter_upwards [h₁, h₂] with n hn hnt y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hn
      · exact hnt y hy
  exact allmem fun x _ => allmem fun y _ => hp' x y

theorem motif_limit_test {α β : Type*} [DecidableEq β] (f : ℕ → α → β)
    (hp : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    (s : Finset α) (B : Set α) (A : ℕ → Set β)
    (ht : ∀ x ∈ s, x ∈ B → ∀ᶠ n in atTop, f n x ∈ A n) :
    ∀ᶠ n in atTop, (s.filter fun x => x ∈ B).card ≤
      ((s.image (f n)).filter fun y => y ∈ A n).card := by
  classical
  let T := s.filter fun x => x ∈ B
  have hg (t : Finset α) (hh : ∀ x ∈ t, ∀ᶠ n in atTop, f n x ∈ A n) :
      ∀ᶠ n in atTop, ∀ x ∈ t, f n x ∈ A n := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
      have h₁ := hh x (Finset.mem_insert_self _ _)
      have h₂ := ih (fun y hy => hh y (Finset.mem_insert_of_mem hy))
      filter_upwards [h₁,h₂] with n hn hnt y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hn
      · exact hnt y hy
  have hT := hg T (fun x hx => ht x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
  filter_upwards [motif_eventually_no_merges f hp T, hT] with n hn hnear
  change T.card ≤ _
  calc
    _ = (T.image (f n)).card := (Finset.card_image_of_injOn hn).symm
    _ ≤ _ := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1, hnear x hx⟩

#check MeasureTheory.lintegral_liminf_le
#check Filter.le_liminf_of_le
#check Filter.liminf_le_of_le
```
