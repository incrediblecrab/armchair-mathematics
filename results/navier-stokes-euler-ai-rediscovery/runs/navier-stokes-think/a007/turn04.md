```lean
section

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian RealInnerProductSpace

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1500000 in
theorem NSGlobalSol.hasDerivWithinAt_cutoff_energy
    {ν : ℝ} {u₀ : V₃ → V₃} {f v : V₃ → ℝ → V₃} {p : V₃ → ℝ → ℝ}
    (h : NSGlobalSol ν u₀ f v p) {φ : V₃ → ℝ} {x : V₃}
    (hφ : DifferentiableAt ℝ φ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => φ x * (‖v x s‖ ^ 2 / 2))
      (φ x * (ν * ⟪v x t, Δ (v · t) x⟫_ℝ + ⟪v x t, f x t⟫_ℝ) +
        (‖v x t‖ ^ 2 / 2 + p x t) * fderiv ℝ φ x (v x t) -
        divR (fun y => (φ y * (‖v y t‖ ^ 2 / 2 + p y t)) • v y t) x)
      (Ici 0) t := by
  classical
  have slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {a : V₃ → ℝ → F} (ha : ContDiffOn ℝ ∞ (↿a) (univ ×ˢ Ici 0)) :
      DifferentiableAt ℝ (a · t) x := by
    have hm : MapsTo (fun y : V₃ => (y, t)) univ (univ ×ˢ Ici 0) :=
      fun y _ => ⟨mem_univ y, ht⟩
    exact (contDiffOn_univ.mp (ha.comp (by fun_prop) hm)).differentiable (by simp) x
  have dv := slice h.velocity_smooth
  have dp := slice h.pressure_smooth
  have hm : MapsTo (fun s : ℝ => (x, s)) (Ici 0) (univ ×ˢ Ici 0) :=
    fun _ hs => ⟨mem_univ x, hs⟩
  have dt : DifferentiableWithinAt ℝ (v x) (Ici 0) t :=
    (h.velocity_smooth.comp (by fun_prop) hm).differentiableOn (by simp) t ht
  let Q : V₃ → ℝ := fun z => ‖z‖ ^ 2 / 2
  have hQ (z : V₃) : HasFDerivAt Q (innerSL ℝ z) z := by
    have hs : HasFDerivAt (fun y : V₃ => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
      first
      | exact hasFDerivAt_norm_sq z
      | simpa [two_smul] using (hasFDerivAt_norm_sq z)
      | simpa [two_smul] using (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    convert hs.const_smul ((2 : ℝ)⁻¹) using 1
    · funext y
      change ‖y‖ ^ 2 / 2 = (2 : ℝ)⁻¹ * ‖y‖ ^ 2
      ring
    · norm_num [smul_smul]
  let w := v x t
  let H : V₃ → ℝ := fun y => Q (v y t) + p y t
  let g : V₃ → ℝ := fun y => φ y * H y
  have dH := ((hQ w).comp x dv.hasFDerivAt).add dp.hasFDerivAt
  have dg := hφ.hasFDerivAt.mul dH
  have hgw : fderiv ℝ g x w =
      φ x * (⟪w, fderiv ℝ (v · t) x w⟫_ℝ + fderiv ℝ (p · t) x w) +
        H x * fderiv ℝ φ x w := by
    rw [show fderiv ℝ g x = _ from dg.fderiv]
    simp [H, Function.comp_apply, smul_eq_mul, add_comm] <;> ring
  have hdiv : divR (fun y => g y • v y t) x = fderiv ℝ g x w := by
    have hz : LinearMap.trace ℝ V₃ (fderiv ℝ (v · t) x).toLinearMap = 0 :=
      h.div_free x t ht
    have hr : LinearMap.trace ℝ V₃ ((fderiv ℝ g x).toLinearMap.smulRight w) =
        fderiv ℝ g x w := by simp
    have hg : DifferentiableAt ℝ g x := dg.differentiableAt
    change LinearMap.trace ℝ V₃
      (fderiv ℝ (g • (fun y : V₃ => v y t)) x).toLinearMap = fderiv ℝ g x w
    rw [(hg.hasFDerivAt.smul dv.hasFDerivAt).fderiv]
    change LinearMap.trace ℝ V₃
      (g x • (fderiv ℝ (v · t) x).toLinearMap +
        (fderiv ℝ g x).toLinearMap.smulRight w) = _
    simp only [map_add, map_smul, hz, hr, smul_zero, zero_add]
  have hpwork : fderiv ℝ (p · t) x w = ⟪w, gradient (p · t) x⟫_ℝ := by
    rw [← real_inner_comm w]
    symm
    change ((InnerProductSpace.toDual ℝ V₃) (gradient (p · t) x)) w = _
    simp [gradient]
  have he :
      ⟪w, derivWithin (v x) (Ici 0) t⟫_ℝ + ⟪w, fderiv ℝ (v · t) x w⟫_ℝ =
        ν * ⟪w, Δ (v · t) x⟫_ℝ - ⟪w, gradient (p · t) x⟫_ℝ + ⟪w, f x t⟫_ℝ := by
    simpa only [inner_add_right, inner_sub_right, real_inner_smul_right] using
      congrArg (fun z : V₃ => ⟪w, z⟫_ℝ) (h.equation x t ht)
  have hk : HasDerivWithinAt (fun s => Q (v x s))
      ⟪w, derivWithin (v x) (Ici 0) t⟫_ℝ (Ici 0) t :=
    (hQ w).comp_hasDerivWithinAt t dt.hasDerivWithinAt
  change HasDerivWithinAt (fun s => φ x * Q (v x s))
    (φ x * (ν * ⟪w, Δ (v · t) x⟫_ℝ + ⟪w, f x t⟫_ℝ) +
      H x * fderiv ℝ φ x w - divR (fun y => g y • v y t) x) (Ici 0) t
  rw [hdiv, hgw, hpwork]
  convert hk.const_mul (φ x) using 1
  linear_combination -(φ x) * he

set_option maxHeartbeats 2000000 in
private theorem cutoff_time_derivative_continuous {U J : V₃ × ℝ → ℝ}
    (hU : ContDiffOn ℝ ∞ U (univ ×ˢ Ici 0))
    (hpt : ∀ x s, 0 ≤ s →
      HasDerivWithinAt (fun r => U (x,r)) (J (x,s)) (Ici 0) s) :
    ContinuousOn J (univ ×ˢ Ici 0) := by
  let S : Set (V₃ × ℝ) := univ ×ˢ Ici 0
  have hu : UniqueDiffOn ℝ (Ici (0 : ℝ)) := by
    first | exact uniqueDiffOn_Ici _ | exact uniqueDiffOn_Ici _ _ | exact?
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  have hDU : ContinuousOn (fderivWithin ℝ U S) S := by
    first
    | exact hU.continuousOn_fderivWithin hS (by simp)
    | exact hU.continuousOn_fderivWithin (by simp) hS
  have hJ₀ : ContinuousOn (fun z => fderivWithin ℝ U S z ((0 : V₃),(1 : ℝ))) S := by
    first | exact hDU.clm_apply continuousOn_const | fun_prop
  apply hJ₀.congr
  rintro ⟨x,s⟩ hz
  have hs : 0 ≤ s := hz.2
  have hl : HasDerivAt (fun r : ℝ => (x,r)) ((0 : V₃),(1 : ℝ)) s := by
    first
    | exact (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
    | exact (hasDerivAt_const s x).prod (hasDerivAt_id s)
    | fun_prop
  have hm : MapsTo (fun r : ℝ => (x,r)) (Ici 0) S :=
    fun _ hr => ⟨mem_univ _, hr⟩
  have d := (hU.differentiableOn (by simp) _ hz).hasFDerivWithinAt
  have d' : HasDerivWithinAt (fun r => U (x,r))
      (fderivWithin ℝ U S (x,s) (0,1)) (Ici 0) s := by
    first
    | exact d.comp_hasDerivWithinAt s hl.hasDerivWithinAt hm
    | exact d.comp_hasDerivWithinAt s hm hl.hasDerivWithinAt
  have he := ((hpt x s hs).derivWithin (hu s hs)).symm.trans (d'.derivWithin (hu s hs))
  first | exact he | exact he.symm

set_option maxHeartbeats 3000000 in
private theorem cutoff_time_integral {U J : V₃ × ℝ → ℝ}
    (hU : ContinuousOn U (univ ×ˢ Ici 0)) (hJ : ContinuousOn J (univ ×ˢ Ici 0))
    (hpt : ∀ x s, 0 ≤ s →
      HasDerivWithinAt (fun r => U (x,r)) (J (x,s)) (Ici 0) s)
    {K : Set V₃} (hK : IsCompact K) {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in Icc 0 T, ∫ x in K, J (x,s)) =
      (∫ x in K, U (x,T)) - ∫ x in K, U (x,0) := by
  classical
  have hrect : ContinuousOn J (K ×ˢ Icc 0 T) :=
    hJ.mono (fun z hz => ⟨mem_univ _, hz.2.1⟩)
  have hi₀ : IntegrableOn J (K ×ˢ Icc 0 T)
      ((volume : Measure V₃).prod (volume : Measure ℝ)) := by
    first
    | exact hrect.integrableOn_compact (hK.prod isCompact_Icc)
    | exact (hK.prod isCompact_Icc).integrableOn_of_continuousOn hrect
  have hi : Integrable J ((volume.restrict K).prod (volume.restrict (Icc 0 T))) := by
    first
    | simpa only [Measure.prod_restrict, IntegrableOn] using hi₀
    | rw [Measure.prod_restrict hK.measurableSet measurableSet_Icc]; exact hi₀
    | simpa only [IntegrableOn, Measure.restrict_prod_eq_prod_restrict] using hi₀
    | convert hi₀ using 1 <;> exact?
  have htime (x : V₃) :
      (∫ s in Icc 0 T, J (x,s)) = U (x,T) - U (x,0) := by
    have path : Continuous (fun s : ℝ => (x,s)) := by fun_prop
    have hm : MapsTo (fun s : ℝ => (x,s)) (Icc 0 T) (univ ×ˢ Ici 0) :=
      fun _ hs => ⟨mem_univ _, hs.1⟩
    have hc : ContinuousOn (fun s => U (x,s)) (Icc 0 T) :=
      hU.comp path.continuousOn hm
    have hc' : ContinuousOn (fun s => J (x,s)) (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact hJ.comp path.continuousOn hm
    have hint : IntervalIntegrable (fun s => J (x,s)) volume 0 T := by
      first | exact hc'.intervalIntegrable | exact hc'.intervalIntegrable volume
    have he : (∫ s in (0 : ℝ)..T, J (x,s)) = U (x,T) - U (x,0) := by
      first
      | refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hc ?_ hint
        intro s hs
        have hs0 : 0 ≤ s := by first | exact hs.1 | exact le_of_lt hs.1
        apply (hpt x s hs0).mono
        intro r hr
        first | exact hs0.trans (le_of_lt hr) | exact hs0.trans hr | exact hr.1
      | refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hc ?_ hint
        intro s hs
        exact (hpt x s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
    rw [intervalIntegral.integral_of_le hT] at he
    simpa only [integral_Icc_eq_integral_Ioc] using he
  have hslice (s : ℝ) (hs : 0 ≤ s) : IntegrableOn (fun x => U (x,s)) K := by
    have path : Continuous (fun x : V₃ => (x,s)) := by fun_prop
    have hm : MapsTo (fun x : V₃ => (x,s)) K (univ ×ˢ Ici 0) :=
      fun x _ => ⟨mem_univ x, hs⟩
    have hc : ContinuousOn (fun x => U (x,s)) K := hU.comp path.continuousOn hm
    first | exact hc.integrableOn_compact hK | exact hK.integrableOn_of_continuousOn hc
  calc
    _ = ∫ x in K, ∫ s in Icc 0 T, J (x,s) := by
      first
      | exact (integral_integral_swap (f := fun x s => J (x,s)) hi).symm
      | exact integral_integral_swap (f := fun x s => J (x,s)) hi
    _ = ∫ x in K, (U (x,T) - U (x,0)) := by simp_rw [htime]
    _ = _ := integral_sub (hslice T hT) (hslice 0 le_rfl)

set_option maxHeartbeats 2000000 in
theorem NSGlobalSol.integral_cutoff_energy_balance
    {ν : ℝ} {u₀ : V₃ → V₃} {f v : V₃ → ℝ → V₃} {p : V₃ → ℝ → ℝ}
    (h : NSGlobalSol ν u₀ f v p) {φ : V₃ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {K : Set V₃} (hK : IsCompact K) {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in Icc 0 T, ∫ x in K,
      (φ x * (ν * ⟪v x s, Δ (v · s) x⟫_ℝ + ⟪v x s, f x s⟫_ℝ) +
        (‖v x s‖ ^ 2 / 2 + p x s) * fderiv ℝ φ x (v x s) -
        divR (fun y => (φ y * (‖v y s‖ ^ 2 / 2 + p y s)) • v y s) x)) =
      (∫ x in K, φ x * (‖v x T‖ ^ 2 / 2)) -
        ∫ x in K, φ x * (‖u₀ x‖ ^ 2 / 2) := by
  let S : Set (V₃ × ℝ) := univ ×ˢ Ici 0
  let U : V₃ × ℝ → ℝ := fun z => φ z.1 * (‖v z.1 z.2‖ ^ 2 / 2)
  let J : V₃ × ℝ → ℝ := fun (x,s) =>
    φ x * (ν * ⟪v x s, Δ (v · s) x⟫_ℝ + ⟪v x s, f x s⟫_ℝ) +
      (‖v x s‖ ^ 2 / 2 + p x s) * fderiv ℝ φ x (v x s) -
      divR (fun y => (φ y * (‖v y s‖ ^ 2 / 2 + p y s)) • v y s) x
  have hpt (x : V₃) (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt (fun r => U (x,r)) (J (x,s)) (Ici 0) s :=
    h.hasDerivWithinAt_cutoff_energy (hφ.differentiable (by simp) x) hs
  have hU : ContDiffOn ℝ ∞ U S := by
    have hv : ContDiffOn ℝ ∞ (fun z : V₃ × ℝ => v z.1 z.2) S := h.velocity_smooth
    have hn : ContDiff ℝ ∞ (fun w : V₃ => ‖w‖ ^ 2) := by
      first
      | exact contDiff_norm_sq
      | exact contDiff_norm_sq ℝ
      | simpa only [real_inner_self_eq_norm_sq] using
          (show ContDiff ℝ ∞ (fun w : V₃ => ⟪w,w⟫_ℝ) by fun_prop)
    have hn' : ContDiffOn ℝ ∞ (fun z : V₃ × ℝ => ‖v z.1 z.2‖ ^ 2) S :=
      hn.comp_contDiffOn hv
    have hφ' : ContDiffOn ℝ ∞ (fun z : V₃ × ℝ => φ z.1) S :=
      (hφ.comp contDiff_fst).contDiffOn
    simpa only [U, div_eq_mul_inv] using
      hφ'.mul (hn'.mul (show ContDiffOn ℝ ∞ (fun _ : V₃ × ℝ => (2 : ℝ)⁻¹) S
        from contDiffOn_const))
  have hJ : ContinuousOn J S := cutoff_time_derivative_continuous hU hpt
  have he := cutoff_time_integral (U := U) (J := J) hU.continuousOn hJ hpt hK hT
  simpa only [J, U, h.initial_condition] using he

end
```
