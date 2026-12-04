```lean
open scoped ENNReal Classical
open Filter

private theorem motif_eventually_on_finset {α : Type*} (s : Finset α)
    (p : ℕ → α → Prop) (h : ∀ x ∈ s, ∀ᶠ n in atTop, p n x) :
    ∀ᶠ n in atTop, ∀ x ∈ s, p n x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    have h₁ := h x (Finset.mem_insert_self _ _)
    have h₂ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    filter_upwards [h₁, h₂] with n hn hnt y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hn
    · exact hnt y hy

private theorem motif_limit_counts {α β : Type*} [DecidableEq β] (f : ℕ → α → β)
    (hp : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    (s : Finset α) (B : Set α) (A : ℕ → Set β)
    (ht : ∀ x ∈ s, x ∈ B → ∀ᶠ n in atTop, f n x ∈ A n) :
    ∀ᶠ n in atTop, (s.filter fun x => x ∈ B).card ≤
      ((s.image (f n)).filter fun y => y ∈ A n).card := by
  classical
  let T := s.filter fun x => x ∈ B
  have hpair (x y : α) : ∀ᶠ n in atTop, f n x = f n y → x = y := by
    by_cases h : ∃ j, f j x = f j y
    · obtain ⟨j,hj⟩ := h
      filter_upwards [eventually_gt_atTop j] with n hn he
      exact hp n j (Ne.symm (Nat.ne_of_lt hn)) (Prod.ext he hj)
    · exact Eventually.of_forall fun n he => (h ⟨n,he⟩).elim
  have hinj : ∀ᶠ n in atTop, Set.InjOn (f n) (↑T : Set α) :=
    motif_eventually_on_finset T _ fun x _ =>
      motif_eventually_on_finset T _ fun y _ => hpair x y
  have hnear := motif_eventually_on_finset T (fun n x => f n x ∈ A n)
    (fun x hx => ht x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
  filter_upwards [hinj,hnear] with n hn hA
  change T.card ≤ _
  calc
    _ = (T.image (f n)).card := (Finset.card_image_of_injOn hn).symm
    _ ≤ _ := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1, hA x hx⟩

theorem motif_limit_intensity {Ω α β : Type*} [MeasurableSpace Ω] [DecidableEq β]
    (μ : Measure Ω) (F : Ω → Finset α) (f : ℕ → α → β)
    (hp : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    (B : Set α) (A : ℕ → Set β) (cap : ℕ → ℝ≥0∞)
    (ht : ∀ᵐ w ∂μ, ∀ x ∈ F w, x ∈ B → ∀ᶠ n in atTop, f n x ∈ A n)
    (hm : ∀ n, Measurable (fun w => ((((F w).image (f n)).filter
      fun y => y ∈ A n).card : ℝ≥0∞)))
    (hc : ∀ n, (∫⁻ w, ((((F w).image (f n)).filter fun y => y ∈ A n).card : ℝ≥0∞) ∂μ)
      ≤ cap n) :
    (∫⁻ w, (((F w).filter fun x => x ∈ B).card : ℝ≥0∞) ∂μ) ≤ liminf cap atTop := by
  classical
  let g (n : ℕ) (w : Ω) : ℝ≥0∞ :=
    (((F w).image (f n)).filter fun y => y ∈ A n).card
  calc
    _ ≤ ∫⁻ w, liminf (fun n => g n w) atTop ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ht] with w hw
      apply Filter.le_liminf_of_le (by isBoundedDefault)
      filter_upwards [motif_limit_counts f hp (F w) B A hw] with n hn
      change ((_ : ℕ) : ℝ≥0∞) ≤ ((_ : ℕ) : ℝ≥0∞)
      exact_mod_cast hn
    _ ≤ liminf (fun n => ∫⁻ w, g n w ∂μ) atTop :=
      MeasureTheory.lintegral_liminf_le hm
    _ ≤ _ := Filter.liminf_le_liminf (Eventually.of_forall hc)

-- Work with subsets of the LIMIT PLANE, not open sets in ambient space,
-- which would have infinite 2-dimensional measure. A line through x of
-- direction v n intersects the limit plane at the point w (v n) below.
theorem motif_projected_test_open (u : Space) (hu : ‖u‖ = 1)
    (v : ℕ → Space) (hv : Tendsto v atTop (nhds u)) (hv₁ : ∀ n, ‖v n‖ = 1)
    (O : Set Space) (hO : IsOpen O) (x : Space) (hx : projection u x ∈ O) :
    ∀ᶠ n in atTop, projection (v n) x ∈
      projection (v n) '' {y : Space | inner ℝ u y = 0 ∧ y ∈ O} := by
  let w (a : Space) := x - (inner ℝ u x / inner ℝ u a) • a
  have hne : inner ℝ u u ≠ 0 := by simp [real_inner_self_eq_norm_sq, hu]
  have hwu : w u = projection u x := by
    simp [w, projection, real_inner_self_eq_norm_sq, hu]
  have hw : ContinuousAt w u := by
    dsimp only [w]
    fun_prop (disch := assumption)
  have ho : ∀ᶠ n in atTop, w (v n) ∈ O :=
    (hw.tendsto.comp hv) (hO.mem_nhds (hwu ▸ hx))
  have hi : Continuous (fun a : Space => inner ℝ u a) := by fun_prop
  have hn : ∀ᶠ n in atTop, inner ℝ u (v n) ≠ 0 :=
    (hi.continuousAt.tendsto.comp hv).eventually_ne hne
  filter_upwards [ho,hn] with n hmem hd
  refine ⟨w (v n), ⟨?_,hmem⟩, ?_⟩
  · dsimp only [w]
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hd, sub_self]
  · simp only [w, projection, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv₁ n, one_pow, mul_one, sub_smul]
    abel

#check Measure.euclideanHausdorffMeasure
#check LipschitzWith.hausdorffMeasure_image_le
```
