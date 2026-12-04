```lean
open CircleCascade in
/-- A finite-time pressure test for two distinct material particles. Taking
`φ(t) = 1 - t/T` bounds the weighted integral of `k` by `1/T` plus the
initial logarithmic separation rate. The test needs neither torque freedom
nor monotone separation. -/
theorem EulerGlobalSol.material_pair_pressure_test
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {x y : ℝ → X} {T : ℝ} (hT : 0 < T)
    (cx : ContinuousOn x (Icc 0 T)) (cy : ContinuousOn y (Icc 0 T))
    (hx : ∀ t ∈ Ioo 0 T, HasDerivAt x (v (x t) t) t)
    (hy : ∀ t ∈ Ioo 0 T, HasDerivAt y (v (y t) t) t)
    (hsep : ∀ t ∈ Icc 0 T, x t ≠ y t)
    {φ ψ k : ℝ → ℝ} (hφ : ∀ t, HasDerivAt φ (ψ t) t)
    (cψ : Continuous ψ) (ck : Continuous k) (hEnd : φ T = 0)
    (hk : ∀ t ∈ Ioo 0 T,
      let z := x t - y t
      let w := v (x t) t - v (y t) t
      let g := gradient (p · t) (x t) - gradient (p · t) (y t)
      k t ≤ (inner ℝ z g - ‖w‖ ^ 2) / ‖z‖ ^ 2 +
        (inner ℝ z w / ‖z‖ ^ 2) ^ 2) :
    (∫ t in (0 : ℝ)..T, φ t ^ 2 * k t - ψ t ^ 2) ≤
      φ 0 ^ 2 * (inner ℝ (x 0 - y 0) (u₀ (x 0) - u₀ (y 0)) /
        ‖x 0 - y 0‖ ^ 2) := by
  classical
  let Z := fun t => x t - y t
  let W := fun t => v (x t) t - v (y t) t
  let G := fun t => gradient (p · t) (x t) - gradient (p · t) (y t)
  let D := fun t => ‖Z t‖ ^ 2
  let N := fun t => inner ℝ (Z t) (W t)
  let f := fun t => φ t ^ 2 * k t - ψ t ^ 2
  let A := fun t => ∫ s in (0 : ℝ)..t, f s
  let B := fun t => A t + φ t ^ 2 * (N t / D t)
  have hpos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < D t :=
    pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hsep t ht))) 2
  have cv (q : ℝ → X) (cq : ContinuousOn q (Icc 0 T)) :
      ContinuousOn (fun t => v (q t) t) (Icc 0 T) := by
    have cp : ContinuousOn (fun t => (q t, t)) (Icc 0 T) :=
      cq.prodMk continuousOn_id
    have hm : MapsTo (fun t => (q t, t)) (Icc 0 T) (univ ×ˢ Ici 0) :=
      fun t ht => ⟨mem_univ _, ht.1⟩
    exact hs.v_smooth.continuousOn.comp cp hm
  have cZ : ContinuousOn Z (Icc 0 T) := cx.sub cy
  have cW : ContinuousOn W (Icc 0 T) := (cv x cx).sub (cv y cy)
  have cN : ContinuousOn N (Icc 0 T) := by
    first
    | exact cZ.inner cW
    | exact cZ.inner ℝ cW
    | exact cZ.inner (𝕜 := ℝ) cW
  have cD : ContinuousOn D (Icc 0 T) := cZ.norm.pow 2
  have cφ : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hφ t).continuousAt
  have cf : Continuous f := ((cφ.pow 2).mul ck).sub (cψ.pow 2)
  have hA (t : ℝ) : HasDerivAt A (f t) t := by
    dsimp only [A]
    first
    | exact (cf.integral_hasStrictDerivAt 0 t).hasDerivAt
    | exact cf.integral_hasDerivAt 0 t
    | apply intervalIntegral.integral_hasDerivAt_right
      all_goals first
        | exact cf.intervalIntegrable 0 t
        | exact cf.continuousAt
        | exact cf.stronglyMeasurable.stronglyMeasurableAtFilter
        | exact cf.aestronglyMeasurable.stronglyMeasurableAtFilter
        | exact cf.stronglyMeasurable.stronglyMeasurableAtFilter ..
        | exact cf.aestronglyMeasurable.stronglyMeasurableAtFilter ..
  have cA : Continuous A := continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt
  have cB : ContinuousOn B (Icc 0 T) :=
    cA.continuousOn.add ((cφ.continuousOn.pow 2).mul
      (cN.div cD (fun t ht => (hpos t ht).ne')))
  have innerD {l m : ℝ → X} {t : ℝ} {a b : X}
      (hl : HasDerivAt l a t) (hm : HasDerivAt m b t) :
      HasDerivAt (fun s => inner ℝ (l s) (m s))
        (inner ℝ a (m t) + inner ℝ (l t) b) t := by
    first
    | simpa only [add_comm, real_inner_comm] using (hl.inner (𝕜 := ℝ) hm)
    | simpa only [add_comm, real_inner_comm] using (hl.inner ℝ hm)
    | simpa only [add_comm, real_inner_comm] using (hl.inner hm)
  have hB (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ∃ d : ℝ, HasDerivAt B d t ∧ d ≤ 0 := by
    have hn := (hpos t ⟨ht.1.le, ht.2.le⟩).ne'
    have hz : HasDerivAt Z (W t) t := (hx t ht).sub (hy t ht)
    have hw : HasDerivAt W (-G t) t := by
      have hh := (material_acceleration hs ht.1 (hx t ht)).sub
        (material_acceleration hs ht.1 (hy t ht))
      convert hh using 1 <;> dsimp [G, W] <;> abel
    have hd : HasDerivAt D (2 * N t) t := by
      simpa only [D, N, real_inner_self_eq_norm_sq, two_mul, real_inner_comm]
        using innerD hz hz
    have hnum : HasDerivAt N (‖W t‖ ^ 2 - inner ℝ (Z t) (G t)) t := by
      simpa only [N, real_inner_self_eq_norm_sq, inner_neg_right, sub_eq_add_neg]
        using innerD hz hw
    let K := (inner ℝ (Z t) (G t) - ‖W t‖ ^ 2) / D t + (N t / D t) ^ 2
    have hlower : k t ≤ K := hk t ht
    have hsign :
        φ t ^ 2 * (k t - K) - (ψ t - φ t * (N t / D t)) ^ 2 ≤ 0 :=
      sub_nonpos.mpr (le_trans
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hlower))
        (sq_nonneg _))
    refine ⟨_, (hA t).add (((hφ t).pow 2).mul (hnum.div hd hn)), ?_⟩
    convert hsign using 1 <;> dsimp only [f, K] <;> norm_num <;>
      field_simp [hn] <;> ring
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope B hT cB
    (fun t ht => (hB t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨d, hd, hnon⟩ := hB c hc
  rw [hd.deriv] at he
  have he' := (eq_div_iff (sub_ne_zero.mpr hT.ne')).mp he
  have hle : B T ≤ B 0 := by
    linarith only [he', mul_nonpos_of_nonpos_of_nonneg hnon (sub_nonneg.mpr hT.le)]
  simpa [B, A, f, hEnd, N, D, Z, W, hs.init] using hle
```
