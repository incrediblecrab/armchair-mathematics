```lean
open scoped ENNReal Classical
open Filter

private theorem motif_all_eventually {α : Type*} (s : Finset α)
    (p : ℕ → α → Prop) (h : ∀ x ∈ s, ∀ᶠ n in atTop, p n x) :
    ∀ᶠ n in atTop, ∀ x ∈ s, p n x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    have h₁ := h x (Finset.mem_insert_self _ _)
    have h₂ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    filter_upwards [h₁,h₂] with n hn hnt y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hn
    · exact hnt y hy

private theorem motif_two_views (u v : Space) (hn : ∀ t : ℝ, u ≠ t • v) :
    Function.Injective (fun x => (projection u x, projection v x)) := by
  have par (w x y : Space) (h : projection w x = projection w y) :
      x - y = (inner ℝ w x - inner ℝ w y) • w := by
    calc
      _ = (projection w x - projection w y) + (inner ℝ w x - inner ℝ w y) • w := by
        unfold projection
        rw [sub_smul]
        abel
      _ = _ := by rw [h, sub_self, zero_add]
  intro x y he
  have hu := par u x y (congrArg Prod.fst he)
  have hv := par v x y (congrArg Prod.snd he)
  let a := inner ℝ u x - inner ℝ u y
  let b := inner ℝ v x - inner ℝ v y
  change x - y = a • u at hu
  change x - y = b • v at hv
  by_cases ha : a = 0
  · exact sub_eq_zero.mp (by simpa [ha] using hu)
  · exfalso
    apply hn (a⁻¹ * b)
    calc
      u = a⁻¹ • (a • u) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      _ = a⁻¹ • (b • v) := by rw [← hu, hv]
      _ = _ := smul_smul _ _ _

private theorem motif_projection_area_contract (a : Space) (ha : ‖a‖ = 1) (S : Set Space) :
    Measure.euclideanHausdorffMeasure 2 (projection a '' S) ≤
      Measure.euclideanHausdorffMeasure 2 S := by
  have hsub (x y : Space) : projection a (x-y) = projection a x - projection a y := by
    simp only [projection, inner_sub_right, sub_smul]
    abel
  have hnorm (z : Space) : ‖projection a z‖ ≤ ‖z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [projection, norm_sub_sq_real, real_inner_smul_right, norm_smul, ha, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_comm z a]
    nlinarith only [sq_nonneg (inner ℝ a z)]
  have hlip : LipschitzWith 1 (projection a) := by
    first | apply LipschitzWith.of_dist_le_mul | rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa [dist_eq_norm, hsub] using hnorm (x-y)
  have h := hlip.hausdorffMeasure_image_le (d := (2 : ℝ)) (by norm_num) S
  norm_num at h
  simp only [Measure.euclideanHausdorffMeasure, Measure.smul_apply, smul_eq_mul]
  gcongr <;> exact h

-- A law satisfying distinct-count area domination on a sequence of
-- nonparallel axes has FULL point-count area domination on its limit
-- axis, on every relatively open test. In particular no uniform bound
-- on the number, diameter or separation of the points is required.
theorem motif_accumulating_axis {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → Finset Space) (u : Space) (hu : ‖u‖ = 1)
    (v : ℕ → Space) (hv : Tendsto v atTop (nhds u)) (hv₁ : ∀ n, ‖v n‖ = 1)
    (hn : ∀ i j, i ≠ j → ∀ t : ℝ, v i ≠ t • v j)
    (hm : ∀ n (A : Set Space), MeasurableSet A → Measurable (fun w =>
      ((((F w).image (projection (v n))).filter fun y => y ∈ A).card : ℝ≥0∞)))
    (hc : ∀ n (A : Set Space), MeasurableSet A →
      (∫⁻ w, ((((F w).image (projection (v n))).filter fun y => y ∈ A).card : ℝ≥0∞) ∂μ) ≤
        Measure.euclideanHausdorffMeasure 2 A)
    (O : Set Space) (hO : IsOpen O) :
    (∫⁻ w, (((F w).filter fun x => projection u x ∈ O).card : ℝ≥0∞) ∂μ) ≤
      Measure.euclideanHausdorffMeasure 2 {p : Space | inner ℝ u p = 0 ∧ p ∈ O} := by
  classical
  let lift (a p : Space) := p - (inner ℝ u p / inner ℝ u a) • a
  let S := {p : Space | inner ℝ u p = 0 ∧ p ∈ O}
  let A (n : ℕ) : Set Space := if inner ℝ u (v n) = 0 then ∅ else
    {p : Space | inner ℝ (v n) p = 0} ∩ (lift (v n) ⁻¹' O)
  have hmA (n : ℕ) : MeasurableSet (A n) := by
    dsimp only [A]
    split_ifs
    · exact MeasurableSet.empty
    · apply MeasurableSet.inter
      · exact (isClosed_eq (by fun_prop) continuous_const).measurableSet
      · apply MeasurableSet.preimage hO.measurableSet
        dsimp only [lift]
        fun_prop
  have harea (n : ℕ) : Measure.euclideanHausdorffMeasure 2 (A n) ≤
      Measure.euclideanHausdorffMeasure 2 S := by
    apply le_trans _ (motif_projection_area_contract (v n) (hv₁ n) S)
    apply measure_mono
    intro p hp
    by_cases hd : inner ℝ u (v n) = 0
    · simp [A,hd] at hp
    · have hp' : inner ℝ (v n) p = 0 ∧ lift (v n) p ∈ O := by
        simpa only [A, if_neg hd, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage] using hp
      refine ⟨lift (v n) p, ⟨?_,hp'.2⟩, ?_⟩
      · simp only [lift, inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hd, sub_self]
      · simp only [lift, projection, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hv₁ n, one_pow, mul_one, hp'.1, zero_sub, neg_smul]
        abel
  have hne : inner ℝ u u ≠ 0 := by simp [hu]
  have hnon : ∀ᶠ n in atTop, inner ℝ u (v n) ≠ 0 := by
    have H : Continuous (fun a : Space => inner ℝ u a) := by fun_prop
    exact (H.continuousAt.tendsto.comp hv).eventually_ne hne
  have hperp (a p : Space) (ha : ‖a‖ = 1) : inner ℝ a (projection a p) = 0 := by
    simp [projection, inner_sub_right, real_inner_smul_right, ha]
  have hnear (x : Space) (hx : projection u x ∈ O) :
      ∀ᶠ n in atTop, projection (v n) x ∈ A n := by
    have H : ContinuousAt (fun a => lift a (projection a x)) u := by
      unfold lift projection
      fun_prop (disch := assumption)
    have he : lift u (projection u x) = projection u x := by
      simp [lift, hperp u x hu]
    have H' := (H.tendsto.comp hv) (hO.mem_nhds (he ▸ hx))
    filter_upwards [hnon,H'] with n hd ho
    simpa only [A, if_neg hd, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage] using
      And.intro (hperp (v n) x (hv₁ n)) ho
  have hpairs (x y : Space) :
      ∀ᶠ n in atTop, projection (v n) x = projection (v n) y → x = y := by
    by_cases h : ∃ j, projection (v j) x = projection (v j) y
    · obtain ⟨j,hj⟩ := h
      filter_upwards [eventually_gt_atTop j] with n hgt he
      exact motif_two_views _ _ (hn n j (Ne.symm (Nat.ne_of_lt hgt))) (Prod.ext he hj)
    · exact Eventually.of_forall fun n he => (h ⟨n,he⟩).elim
  let g (n : ℕ) (w : Ω) : ℝ≥0∞ :=
    (((F w).image (projection (v n))).filter fun y => y ∈ A n).card
  have hpoint (w : Ω) :
      (((F w).filter fun x => projection u x ∈ O).card : ℝ≥0∞) ≤
        liminf (fun n => g n w) atTop := by
    let T := (F w).filter fun x => projection u x ∈ O
    have hinj : ∀ᶠ n in atTop, Set.InjOn (projection (v n)) (↑T : Set Space) :=
      motif_all_eventually T _ fun x _ => motif_all_eventually T _ fun y _ => hpairs x y
    have hh := motif_all_eventually T (fun n x => projection (v n) x ∈ A n)
      (fun x hx => hnear x (Finset.mem_filter.mp hx).2)
    apply Filter.le_liminf_of_le (by isBoundedDefault)
    filter_upwards [hinj,hh] with n hi ha
    have hcard : T.card ≤ (((F w).image (projection (v n))).filter fun y => y ∈ A n).card := by
      rw [← Finset.card_image_of_injOn hi]
      apply Finset.card_le_card
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1,ha x hx⟩
    change (T.card : ℝ≥0∞) ≤ ((_ : ℕ) : ℝ≥0∞)
    exact_mod_cast hcard
  calc
    _ ≤ ∫⁻ w, liminf (fun n => g n w) atTop ∂μ := lintegral_mono hpoint
    _ ≤ liminf (fun n => ∫⁻ w, g n w ∂μ) atTop :=
      MeasureTheory.lintegral_liminf_le (fun n => hm n (A n) (hmA n))
    _ ≤ _ := by
      apply Filter.liminf_le_of_le (by isBoundedDefault)
      intro b hb
      obtain ⟨n,hn'⟩ := hb.exists
      exact hn'.trans ((hc n (A n) (hmA n)).trans (harea n))
```
