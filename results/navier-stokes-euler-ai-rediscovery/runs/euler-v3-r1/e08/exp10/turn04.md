```lean
namespace TwoSnapshot

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem retained_mass {u v F : X → X} {A H B : Set X} {q L : ℝ}
    (hq : 0 < q)
    (hA : MeasurableSet A) (hH : MeasurableSet H) (hB : MeasurableSet B)
    (hsub : H ⊆ A) (keep : MapsTo F (A \ H) B)
    (hF : MeasurePreserving F volume volume) (hEmb : MeasurableEmbedding F)
    (iu : Integrable (fun x => ‖u x‖ ^ q))
    (iv : IntegrableOn (fun x => ‖v x‖ ^ q) B)
    (lo : ∀ x ∈ A \ H, Real.exp (-L) * ‖u x‖ ≤ ‖v (F x)‖) :
    Real.exp (-q * L) * ((∫ x in A, ‖u x‖ ^ q) - ∫ x in H, ‖u x‖ ^ q) ≤
      ∫ x in B, ‖v x‖ ^ q := by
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
      · simp only [Set.indicator_of_mem ha, Set.indicator_of_mem hh]
        linarith only [hn]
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
  linarith only [key]

theorem exit_action {Z w : ℝ → X} {S R r : ℝ}
    (hS : 0 < S) (hr : r ≤ R) (hstart : ‖Z 0‖ ≤ r)
    (hexit : ∃ s ∈ Icc 0 S, R ≤ ‖Z s‖)
    (cw : ContinuousOn w (uIcc 0 S))
    (hw : ∀ t ∈ uIcc 0 S, HasDerivAt Z (w t) t) :
    (R - r) ^ 2 ≤ S * ∫ t in 0..S, ‖w t‖ ^ 2 := by
  obtain ⟨s, hs, hfar⟩ := hexit
  have h₁ : uIcc 0 s ⊆ uIcc 0 S := by
    rw [uIcc_of_le hs.1, uIcc_of_le hS.le]
    exact Icc_subset_Icc le_rfl hs.2
  have h₂ : uIcc s S ⊆ uIcc 0 S := by
    rw [uIcc_of_le hs.2, uIcc_of_le hS.le]
    exact Icc_subset_Icc hs.1 le_rfl
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun t ht => hw t (h₁ ht)) (cw.mono h₁).intervalIntegrable
  have hn : ‖Z s - Z 0‖ ≤ ∫ t in 0..s, ‖w t‖ := by
    rw [← he]
    exact intervalIntegral.norm_integral_le_integral_norm hs.1
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (cw.norm.mono h₁).intervalIntegrable (cw.norm.mono h₂).intervalIntegrable
  have hpos : 0 ≤ ∫ t in s..S, ‖w t‖ :=
    intervalIntegral.integral_nonneg hs.2 (fun t _ => norm_nonneg _)
  have hd : R - r ≤ ∫ t in 0..S, ‖w t‖ := by
    linarith only [norm_sub_norm_le (Z s) (Z 0), hstart, hfar, hn, ha, hpos]
  have hc := VortexTube.projected_time_action hS cw.norm
  simpa only [sub_zero] using (pow_le_pow_left₀ (sub_nonneg.mpr hr) hd 2).trans hc

theorem exit_volume {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (Z w : A → ℝ → X) {S R r E : ℝ} (hS : 0 < S) (hr : r < R)
    (start : ∀ᵐ x ∂μ, ‖Z x 0‖ ≤ r)
    (exits : ∀ᵐ x ∂μ, ∃ t ∈ Icc 0 S, R ≤ ‖Z x t‖)
    (cw : ∀ᵐ x ∂μ, ContinuousOn (w x) (uIcc 0 S))
    (hw : ∀ᵐ x ∂μ, ∀ t ∈ uIcc 0 S, HasDerivAt (Z x) (w x t) t)
    (ia : Integrable (fun x => ∫ t in 0..S, ‖w x t‖ ^ 2) μ)
    (ip : Integrable (Function.uncurry (fun x t => ‖w x t‖ ^ 2))
      (μ.prod (volume.restrict (Ioc 0 S))))
    (it : IntervalIntegrable (fun t => ∫ x, ‖w x t‖ ^ 2 ∂μ) volume 0 S)
    (rate : ∀ t ∈ Icc 0 S, (∫ x, ‖w x t‖ ^ 2 ∂μ) ≤ E * Real.exp (-2 * t)) :
    μ.real univ ≤ E * S * (1 - Real.exp (-2 * S)) / (2 * (R - r) ^ 2) := by
  have hpt : ∀ᵐ x ∂μ, (R - r) ^ 2 ≤ S * ∫ t in 0..S, ‖w x t‖ ^ 2 := by
    filter_upwards [start, exits, cw, hw] with x hx hx' cx dx
    exact exit_action hS hr.le hx hx' cx dx
  have hagg := integral_mono_ae (integrable_const ((R - r) ^ 2) (μ := μ))
    (ia.const_mul S) hpt
  simp only [integral_const, smul_eq_mul, integral_const_mul] at hagg
  have hs : (∫ x, (∫ t in 0..S, ‖w x t‖ ^ 2) ∂μ) =
      ∫ t in 0..S, ∫ x, ‖w x t‖ ^ 2 ∂μ := by
    simp only [intervalIntegral.integral_of_le hS.le]
    exact integral_integral_swap ip
  rw [hs] at hagg
  have ce : Continuous (fun t : ℝ => E * Real.exp (-2 * t)) := by fun_prop
  have hupper := intervalIntegral.integral_mono_on hS.le it (ce.intervalIntegrable 0 S) rate
  have hd (t : ℝ) (_ : t ∈ uIcc 0 S) :
      HasDerivAt (fun s : ℝ => (-E / 2) * Real.exp (-2 * s))
        (E * Real.exp (-2 * t)) t := by
    convert (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp.const_mul (-E / 2)) using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ce.intervalIntegrable 0 S)] at hupper
  simp only [mul_zero, Real.exp_zero, mul_one] at hupper
  apply (le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hr)))).2
  nlinarith only [hagg, mul_le_mul_of_nonneg_left hupper hS.le]

end TwoSnapshot

#check Real.add_one_le_exp
#check integral_mul_le_Lp_mul_Lq_of_nonneg
#check integral_mul_norm_le_Lp_mul_Lq
#check ConvexOn.map_integral_le
#check norm_le_gronwallBound_of_norm_deriv_right_le
```
