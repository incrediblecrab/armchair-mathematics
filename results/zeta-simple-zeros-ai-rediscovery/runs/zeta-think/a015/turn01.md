```lean
open Filter MeasureTheory Set Real in
open scoped Topology in
theorem gaussian_packet_integral_jets
    {U : Set ℝ} (hU : IsOpen U) (k : ℕ)
    (J : ℕ → ℝ → ℝ → ℂ) (C : ℕ → ℝ)
    (hbase : ∀ t ∈ U, AEStronglyMeasurable (J 0 t) volume)
    (hder : ∀ j < k, ∀ t ∈ U, ∀ v,
      HasDerivAt (fun x => J j x v) (J (j + 1) t v) t)
    (hbound : ∀ j ≤ k, ∀ t ∈ U, ∀ v,
      ‖J j t v‖ ≤ C j * Real.exp (-(v ^ 2))) :
    (∀ j < k, ∀ t ∈ U,
      HasDerivAt (fun x => ∫ v, J j x v) (∫ v, J (j + 1) t v) t) ∧
    (∀ j ≤ k, ∀ t ∈ U, Integrable (J j t) ∧
      iteratedDeriv j (fun x => ∫ v, J 0 x v) t = (∫ v, J j t v) ∧
      ‖iteratedDeriv j (fun x => ∫ v, J 0 x v) t‖ ≤ C j * Real.sqrt Real.pi) := by
  classical
  have hm : ∀ j ≤ k, ∀ t ∈ U, AEStronglyMeasurable (J j t) volume := by
    intro j
    induction j with
    | zero => exact fun _ => hbase
    | succ j ih =>
      intro hj t ht
      have hmj := ih (show j ≤ k by omega)
      let q (x v : ℝ) : ℂ :=
        if x ∈ U then slope (fun u => J j u v) t x else 0
      have hq (x : ℝ) : AEStronglyMeasurable (q x) volume := by
        by_cases hx : x ∈ U
        · simpa only [q, if_pos hx, slope, vsub_eq_sub] using
            ((hmj x hx).sub (hmj t ht)).const_smul ((x - t)⁻¹)
        · simpa only [q, if_neg hx] using
            (aestronglyMeasurable_const :
              AEStronglyMeasurable (fun _ : ℝ => (0 : ℂ)) volume)
      have hloc : ∀ᶠ x in 𝓝[≠] t, x ∈ U :=
        (show ∀ᶠ x in 𝓝 t, x ∈ U from hU.mem_nhds ht).filter_mono nhdsWithin_le_nhds
      have hlim : ∀ᵐ v : ℝ ∂volume,
          Tendsto (fun x => q x v) (𝓝[≠] t) (𝓝 (J (j + 1) t v)) := by
        apply Eventually.of_forall
        intro v
        apply (hasDerivAt_iff_tendsto_slope.mp (hder j (by omega) t ht v)).congr'
        filter_upwards [hloc] with x hx
        simp [q, hx]
      first
      | exact aestronglyMeasurable_of_tendsto_ae _ hq hlim
      | exact aestronglyMeasurable_of_tendsto_ae _ (Eventually.of_forall hq) hlim
      | apply aestronglyMeasurable_of_tendsto_ae <;> assumption
  let W (j : ℕ) (v : ℝ) := C j * Real.exp (-(v ^ 2))
  have hg : Integrable (fun v : ℝ => Real.exp (-(v ^ 2))) := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hw (j : ℕ) : Integrable (W j) := hg.const_mul (C j)
  have hi (j : ℕ) (hj : j ≤ k) (t : ℝ) (ht : t ∈ U) : Integrable (J j t) :=
    (hw j).mono' (hm j hj t ht) (Eventually.of_forall (hbound j hj t ht))
  have hdI (j : ℕ) (hj : j < k) (t : ℝ) (ht : t ∈ U) :
      HasDerivAt (fun x => ∫ v, J j x v) (∫ v, J (j + 1) t v) t := by
    have hnh := hU.mem_nhds ht
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnh
    have hf : ∀ᶠ x in 𝓝 t, AEStronglyMeasurable (J j x) volume :=
      hnh.mono (fun x hx => hm j hj.le x hx)
    have hfi := hi j hj.le t ht
    have hfm := hm (j + 1) (by omega) t ht
    have hwi := hw (j + 1)
    have hb : ∀ᵐ v : ℝ ∂volume, ∀ x ∈ U, ‖J (j + 1) x v‖ ≤ W (j + 1) v :=
      Eventually.of_forall (fun v x hx => hbound _ (by omega) x hx v)
    have hd : ∀ᵐ v : ℝ ∂volume, ∀ x ∈ U,
        HasDerivAt (fun u => J j u v) (J (j + 1) x v) x :=
      Eventually.of_forall (fun v x hx => hder j hj x hx v)
    have hbr : ∀ᵐ v : ℝ ∂volume, ∀ x ∈ Metric.ball t r,
        ‖J (j + 1) x v‖ ≤ W (j + 1) v :=
      hb.mono (fun _ hv x hx => hv x (hball hx))
    have hdr : ∀ᵐ v : ℝ ∂volume, ∀ x ∈ Metric.ball t r,
        HasDerivAt (fun u => J j u v) (J (j + 1) x v) x :=
      hd.mono (fun _ hv x hx => hv x (hball hx))
    suffices H : Integrable (J (j + 1) t) ∧
        HasDerivAt (fun x => ∫ v, J j x v) (∫ v, J (j + 1) t v) t from H.2
    first
    | apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := J j) (F' := J (j + 1)) (bound := W (j + 1)) <;> assumption
    | apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (bound := W (j + 1)) <;> assumption
  have heq : ∀ j ≤ k, ∀ t ∈ U,
      iteratedDeriv j (fun x => ∫ v, J 0 x v) t = (∫ v, J j t v) := by
    intro j
    induction j with
    | zero => intros; simp
    | succ j ih =>
      intro hj t ht
      have he : iteratedDeriv j (fun x => ∫ v, J 0 x v) =ᶠ[𝓝 t]
          (fun x => ∫ v, J j x v) :=
        (hU.mem_nhds ht).mono (fun x hx => ih (by omega) x hx)
      rw [iteratedDeriv_succ]
      exact he.deriv_eq.trans (hdI j (by omega) t ht).deriv
  refine ⟨hdI, ?_⟩
  intro j hj t ht
  refine ⟨hi j hj t ht, heq j hj t ht, ?_⟩
  rw [heq j hj t ht]
  have hmass : (∫ v : ℝ, Real.exp (-(v ^ 2))) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  calc
    ‖∫ v, J j t v‖ ≤ ∫ v, ‖J j t v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v, W j v := integral_mono (hi j hj t ht).norm (hw j) (hbound j hj t ht)
    _ = C j * Real.sqrt Real.pi := by rw [show W j = _ from rfl, integral_const_mul, hmass]
```
