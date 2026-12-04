```lean
namespace TwoSnapshot

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem mismatch {μ : Measure X} {u w : X → X} {q : ℝ}
    (hq : 0 < q) (hq₁ : q ≤ 1) (cu : Continuous u) (cw : Continuous w)
    (iu : Integrable (fun x => ‖u x‖ ^ q) μ)
    (iw : Integrable (fun x => ‖w x‖ ^ q) μ) :
    (∫ x, ‖u x‖ ^ q ∂μ) - (∫ x, ‖w x‖ ^ q ∂μ) ≤
      ∫ x, ‖u x - w x‖ ^ q ∂μ := by
  have hp (a b : X) : ‖a - b‖ ^ q ≤ ‖a‖ ^ q + ‖b‖ ^ q :=
    (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hq.le).trans
      (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hq.le hq₁)
  have hc : Continuous (fun x => ‖u x - w x‖ ^ q) := by
    fun_prop (disch := positivity)
  have iD : Integrable (fun x => ‖u x - w x‖ ^ q) μ := by
    apply (iu.add iw).mono' hc.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Pi.add_apply] using hp (u x) (w x)
  apply sub_le_iff_le_add.mpr
  rw [← integral_add iD iw]
  apply integral_mono_ae iu (iD.add iw)
  apply Filter.Eventually.of_forall
  intro x
  change ‖u x‖ ^ q ≤ ‖u x - w x‖ ^ q + ‖w x‖ ^ q
  simpa only [sub_neg_eq_add, sub_add_cancel, norm_neg] using hp (u x - w x) (-(w x))

noncomputable def snapshot (u : X → X) (d k : ℝ) (c : X) (x : X) : X :=
  k • u (d⁻¹ • (x - c))

theorem snapshot_mass (u : X → X) (c : X) {d k : ℝ} (hd : 0 < d)
    (hk : 0 < k) (q : ℝ) :
    (∫ x, ‖snapshot u d k c x‖ ^ q) = d ^ 3 * k ^ q * ∫ x, ‖u x‖ ^ q := by
  have ht := integral_sub_right_eq_self (μ := volume)
    (fun x : X => ‖u (d⁻¹ • x)‖ ^ q) c
  have hs := (volume : Measure X).integral_comp_smul (fun x : X => ‖u x‖ ^ q) d⁻¹
  have hs' : (∫ x : X, ‖u (d⁻¹ • x)‖ ^ q) = d ^ 3 * ∫ x, ‖u x‖ ^ q := by
    simpa [X, finrank_euclideanSpace, inv_pow, smul_eq_mul, abs_of_nonneg hd.le,
      abs_of_nonneg (pow_nonneg hd.le 3)] using hs
  simp only [snapshot, norm_smul, Real.norm_eq_abs, abs_of_pos hk,
    Real.mul_rpow hk.le (norm_nonneg _), integral_const_mul]
  rw [ht, hs']
  ring

theorem positive_gap_near_zero {d k L : ℝ} (hd : 0 < d)
    (hshrink : d < 1) (hk : 0 < k) :
    ∀ᶠ q : ℝ in nhds 0, d ^ 3 * k ^ q < Real.exp (-q * L) := by
  have ho : IsOpen {q : ℝ | d ^ 3 * k ^ q < Real.exp (-q * L)} := by
    apply isOpen_lt
    · simp_rw [Real.rpow_def_of_pos hk]
      fun_prop
    · fun_prop
  apply ho.mem_nhds
  change d ^ 3 * k ^ (0 : ℝ) < Real.exp (-(0 : ℝ) * L)
  simpa using (pow_lt_pow_left₀ hshrink hd.le (by decide : (3 : ℕ) ≠ 0) :
    d ^ 3 < (1 : ℝ) ^ 3)

theorem global_floor {u v F : X → X} {d k L q : ℝ} (c : X)
    (hd : 0 < d) (hk : 0 < k) (hq : 0 < q) (hq₁ : q ≤ 1)
    (cu : Continuous u) (cv : Continuous v)
    (iu : Integrable (fun x => ‖u x‖ ^ q))
    (hF : MeasurePreserving F volume volume) (hEmb : MeasurableEmbedding F)
    (lo : ∀ x, Real.exp (-L) * ‖u x‖ ≤ ‖v (F x)‖)
    (hi : ∀ x, ‖v (F x)‖ ≤ Real.exp L * ‖u x‖) :
    (Real.exp (-q * L) - d ^ 3 * k ^ q) * (∫ x, ‖u x‖ ^ q) ≤
      ∫ x, ‖v x - snapshot u d k c x‖ ^ q := by
  have hnon : 0 ≤ ∫ x, ‖u x‖ ^ q := integral_nonneg (fun _ => by positivity)
  rcases hnon.eq_or_lt with hz | hm
  · rw [← hz, mul_zero]
    exact integral_nonneg (fun _ => by positivity)
  have cq : Continuous (fun x => ‖v x‖ ^ q) := by fun_prop (disch := positivity)
  have ip : Integrable (fun x => ‖v (F x)‖ ^ q) := by
    apply (iu.const_mul ((Real.exp L) ^ q)).mono'
      (cq.measurable.comp hF.measurable).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    change ‖‖v (F x)‖ ^ q‖ ≤ (Real.exp L) ^ q * ‖u x‖ ^ q
    have H := Real.rpow_le_rpow (norm_nonneg _) (hi x) hq.le
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _)] using H
  have low : Real.exp (-q * L) * (∫ x, ‖u x‖ ^ q) ≤ ∫ x, ‖v x‖ ^ q := by
    rw [← hF.integral_comp hEmb (fun x => ‖v x‖ ^ q), ← integral_const_mul]
    apply integral_mono_ae (iu.const_mul _) ip
    apply Filter.Eventually.of_forall
    intro x
    have H := Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (lo x) hq.le
    rwa [Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul,
      show -L * q = -q * L by ring] at H
  have iv : Integrable (fun x => ‖v x‖ ^ q) := by
    by_contra hn
    rw [integral_undef hn] at low
    exact (not_le_of_gt (mul_pos (Real.exp_pos _) hm)) low
  have hs := snapshot_mass u c hd hk q
  have iw : Integrable (fun x => ‖snapshot u d k c x‖ ^ q) := by
    by_contra hn
    rw [integral_undef hn] at hs
    exact (mul_pos (mul_pos (pow_pos hd 3) (Real.rpow_pos_of_pos hk q)) hm).ne hs
  have cw : Continuous (snapshot u d k c) := by unfold snapshot; fun_prop
  have H := mismatch hq hq₁ cv cw iv iw
  rw [hs] at H
  rw [sub_mul]
  linarith only [low, H]

theorem retained_floor {u v w F : X → X} {A H B : Set X} {q L : ℝ}
    (hq : 0 < q) (hq₁ : q ≤ 1) (cv : Continuous v) (cw : Continuous w)
    (hA : MeasurableSet A) (hH : MeasurableSet H) (hB : MeasurableSet B)
    (hsub : H ⊆ A) (keep : MapsTo F (A \ H) B)
    (hF : MeasurePreserving F volume volume) (hEmb : MeasurableEmbedding F)
    (iu : Integrable (fun x => ‖u x‖ ^ q))
    (iv : IntegrableOn (fun x => ‖v x‖ ^ q) B)
    (iw : IntegrableOn (fun x => ‖w x‖ ^ q) B)
    (lo : ∀ x ∈ A \ H, Real.exp (-L) * ‖u x‖ ≤ ‖v (F x)‖) :
    Real.exp (-q * L) * ((∫ x in A, ‖u x‖ ^ q) - ∫ x in H, ‖u x‖ ^ q) -
        (∫ x in B, ‖w x‖ ^ q) ≤ ∫ x in B, ‖v x - w x‖ ^ q := by
  let f := fun x => ‖u x‖ ^ q
  let g := fun x => ‖v x‖ ^ q
  let t := Real.exp (-q * L)
  have iA : Integrable (A.indicator f) := iu.indicator hA
  have iH : Integrable (H.indicator f) := iu.indicator hH
  have iB : Integrable (B.indicator g) := (integrable_indicator_iff hB).2 iv
  have ic : Integrable (fun x => B.indicator g (F x)) := by
    first
    | exact (hF.integrable_comp iB.aestronglyMeasurable).2 iB
    | exact (hF.integrable_comp_emb hEmb).2 iB
    | exact hF.integrable_comp_of_integrable iB
  have key : (∫ x, t * A.indicator f x) ≤
      ∫ x, B.indicator g (F x) + t * H.indicator f x := by
    apply integral_mono_ae (iA.const_mul t) (ic.add (iH.const_mul t))
    apply Filter.Eventually.of_forall
    intro x
    change t * A.indicator f x ≤ B.indicator g (F x) + t * H.indicator f x
    have hn : 0 ≤ B.indicator g (F x) := by
      by_cases h : F x ∈ B <;> simp [h, g, Real.rpow_nonneg]
    by_cases ha : x ∈ A
    · by_cases hh : x ∈ H
      · simpa [ha, hh] using le_add_of_nonneg_left (b := t * f x) hn
      · have hx : x ∈ A \ H := ⟨ha, hh⟩
        have h := Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
          (lo x hx) hq.le
        rw [Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul,
          show -L * q = -q * L by ring] at h
        simpa [ha, hh, keep hx, t, f, g] using h
    · have hh : x ∉ H := fun h => ha (hsub h)
      simpa [ha, hh] using hn
  rw [integral_add ic (iH.const_mul t), hF.integral_comp hEmb (B.indicator g)] at key
  simp only [integral_const_mul, integral_indicator hA, integral_indicator hH,
    integral_indicator hB, t, f, g] at key
  have hm := mismatch (μ := volume.restrict B) hq hq₁ cv cw iv iw
  linarith only [key, hm]

end TwoSnapshot
```
