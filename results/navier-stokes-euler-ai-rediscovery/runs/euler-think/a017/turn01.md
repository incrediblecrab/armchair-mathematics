```lean
open CircleCascade in
/-- If two material packets have ballistic endpoints covering the support of the same
nonnegative test with unit mass, each contributing unit mass, their combined signed
pressure work is at least one. Only the terminal packing bound is needed; there is
no adjoint equation or estimate on the velocity gradient. -/
theorem EulerGlobalSol.ballistic_packet_pressure_work
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p)
    {A : Type*} [MeasurableSpace A] (μ : Measure A) (x : A → ℝ → X)
    {T : ℝ} (hT : 0 < T)
    (cx : ∀ a, ContinuousOn (x a) (Icc 0 T))
    (hx : ∀ a t, t ∈ Ioo 0 T → HasDerivAt (x a) (v (x a t) t) t)
    (hm : Measurable (fun a => x a T))
    (hpack : Measure.map (fun a => x a T) μ ≤ volume)
    (f : X → ℝ) (hf : Differentiable ℝ f) (hn : ∀ y, 0 ≤ f y)
    (hi : Integrable f)
    (hlaunch : Integrable (fun a => f (x a 0 + T • u₀ (x a 0))) μ)
    (hw : ∀ a, IntervalIntegrable (fun t =>
      (T - t) * (fderiv ℝ f (x a t + (T - t) • v (x a t) t))
        (gradient (p · t) (x a t))) volume 0 T) :
    (∫ a, f (x a 0 + T • u₀ (x a 0)) ∂μ) - (∫ y : X, f y) ≤
      ∫ a, (∫ t in (0 : ℝ)..T,
        (T - t) * (fderiv ℝ f (x a t + (T - t) • v (x a t) t))
          (gradient (p · t) (x a t))) ∂μ := by
  let b (a : A) (t : ℝ) := x a t + (T - t) • v (x a t) t
  let W (a : A) (t : ℝ) :=
    (T - t) * (fderiv ℝ f (b a t)) (gradient (p · t) (x a t))
  have work (a : A) : (∫ t in (0 : ℝ)..T, W a t) =
      f (x a 0 + T • u₀ (x a 0)) - f (x a T) := by
    let F (t : ℝ) := -f (b a t)
    have cz : ContinuousOn (fun t : ℝ => (x a t, t)) (Icc 0 T) :=
      (cx a).prodMk continuousOn_id
    have mz : MapsTo (fun t : ℝ => (x a t, t)) (Icc 0 T) (univ ×ˢ Ici (0 : ℝ)) :=
      fun _ ht => ⟨mem_univ _, ht.1⟩
    have cv : ContinuousOn (fun t => v (x a t) t) (Icc 0 T) :=
      hs.v_smooth.continuousOn.comp cz mz
    have cb : ContinuousOn (b a) (Icc 0 T) :=
      (cx a).add ((continuousOn_const.sub continuousOn_id).smul cv)
    have cF : ContinuousOn F (Icc 0 T) :=
      (hf.continuous.comp_continuousOn cb).neg
    have dF (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt F (W a t) t := by
      have dv := material_acceleration hs ht.1 (hx a t ht)
      have dl : HasDerivAt (fun s : ℝ => T - s) (-1) t := by
        convert (hasDerivAt_const t T).sub (hasDerivAt_id t) using 1 <;>
          first | rfl | norm_num [Pi.sub_def, id]
      have db : HasDerivAt (b a) (-((T - t) • gradient (p · t) (x a t))) t := by
        convert (hx a t ht).add (dl.smul dv) using 1 <;>
          first | rfl | (simp [neg_smul, smul_neg] <;> abel)
      convert ((hf (b a t)).hasFDerivAt.comp_hasDerivAt t db).neg using 1 <;>
        first | rfl | simp [W, smul_eq_mul]
    have iw : IntervalIntegrable (W a) volume 0 T := hw a
    have he : (∫ t in (0 : ℝ)..T, W a t) = F T - F 0 := by
      first
      | exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le cF dF iw
      | exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT.le cF
          (fun t ht => (dF t ht).hasDerivWithinAt) iw
    rw [he]
    simp [F, b, hs.init] <;> ring
  have hend : Integrable (fun a => f (x a T)) μ :=
    (integrable_map_measure hf.continuous.aestronglyMeasurable hm.aemeasurable).1
      (hi.mono_measure hpack)
  have hmass : (∫ a, f (x a T) ∂μ) ≤ ∫ y : X, f y := by
    calc
      _ = ∫ y, f y ∂(Measure.map (fun a => x a T) μ) :=
        (integral_map hm.aemeasurable hf.continuous.aestronglyMeasurable).symm
      _ ≤ _ := integral_mono_measure hpack (Filter.Eventually.of_forall hn) hi
  change _ ≤ ∫ a, (∫ t in (0 : ℝ)..T, W a t) ∂μ
  simp_rw [work]
  rw [integral_sub hlaunch hend]
  exact sub_le_sub_left hmass _
```
