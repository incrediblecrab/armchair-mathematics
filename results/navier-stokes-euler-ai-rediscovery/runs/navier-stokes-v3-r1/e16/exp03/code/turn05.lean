import Mathlib

namespace Problem

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

noncomputable
def divR (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (fderiv ℝ v x).trace ℝ (EuclideanSpace ℝ (Fin 3))

structure AdmissibleInit (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiff ℝ ∞ u₀
  div_free : ∀ x, divR u₀ x = 0
  decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖) ^ K

structure AdmissibleForce
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiffOn ℝ ∞ (↿f) (Set.univ ×ˢ Set.Ici 0)
  decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ∀ t ≥ 0,
    ‖iteratedFDerivWithin ℝ m (↿f) (Set.univ ×ˢ Set.Ici 0) (x, t)‖ ≤ C / (1 + ‖x‖ + t) ^ K

structure NSGlobalSol (nu : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop where
  equation : ∀ x, ∀ t ≥ 0,
    derivWithin (v x ·) (Set.Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      nu • Δ (v · t) x - gradient (p · t) x + f x t
  div_free : ∀ x, ∀ t ≥ 0, divR (v · t) x = 0
  initial_condition : ∀ x, v x 0 = u₀ x
  velocity_smooth : ContDiffOn ℝ ∞ (↿v) (Set.univ ×ˢ Set.Ici 0)
  pressure_smooth : ContDiffOn ℝ ∞ (↿p) (Set.univ ×ˢ Set.Ici 0)
  square_integrable : ∀ t ≥ 0, MemLp (‖v · t‖) 2
  bounded_energy : ∃ E : ℝ, ∀ t ≥ 0, (∫ x : EuclideanSpace ℝ (Fin 3), ‖v x t‖ ^ 2) < E

def P : Prop :=
  ∀ nu : ℝ, nu > 0 →
    ∀ (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)),
    AdmissibleInit u₀ → AdmissibleForce f → ∃ v p, NSGlobalSol nu u₀ f v p


-- from e01/library/l00
namespace Problem

open ContDiff Set InnerProductSpace MeasureTheory

private abbrev Space3 := EuclideanSpace ℝ (Fin 3)

theorem force_slice_pointwise {f : Space3 → ℝ → Space3} (hf : AdmissibleForce f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, 0 ≤ t →
      ‖f x t‖ ≤ C / (1 + t)^3 / (1 + ‖x‖)^3 := by
  obtain ⟨C, hC⟩ := hf.decay 0 6
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x t ht
  have h₀ : ‖(↿f) (x,t)‖ ≤ C / (1 + ‖x‖ + t) ^ (6 : ℝ) := by
    simpa using hC x t ht
  change ‖f x t‖ ≤ C / (1 + ‖x‖ + t) ^ (6 : ℝ) at h₀
  rw [Real.rpow_ofNat] at h₀
  have h₁ : 1 + t ≤ 1 + ‖x‖ + t := by linarith [norm_nonneg x]
  have h₂ : 1 + ‖x‖ ≤ 1 + ‖x‖ + t := by linarith
  have hd : (1 + t)^3 * (1 + ‖x‖)^3 ≤ (1 + ‖x‖ + t)^6 := calc
    _ ≤ (1 + ‖x‖ + t)^3 * (1 + ‖x‖ + t)^3 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 3)
        (pow_le_pow_left₀ (by positivity) h₂ 3) (by positivity) (by positivity)
    _ = _ := by ring
  calc
    ‖f x t‖ ≤ C / (1 + ‖x‖ + t)^6 := h₀
    _ ≤ max C 0 / (1 + ‖x‖ + t)^6 :=
      div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 / ((1 + t)^3 * (1 + ‖x‖)^3) :=
      div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) hd
    _ = _ := by rw [div_div]

theorem force_slice_continuous {f : Space3 → ℝ → Space3}
    (hf : AdmissibleForce f) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun x => f x t) := by
  have hm : MapsTo (fun x : Space3 => (x, t)) univ (univ ×ˢ Ici 0) :=
    fun x _ => ⟨mem_univ x, ht⟩
  exact continuousOn_univ.mp (hf.smooth.continuousOn.comp (by fun_prop) hm)

private noncomputable def spatialWeight (x : Space3) : ℝ := ((1 + ‖x‖)^3)⁻¹

private theorem spatialWeight_nonneg (x : Space3) : 0 ≤ spatialWeight x := by
  unfold spatialWeight
  positivity

private theorem spatialWeight_memLp : MemLp spatialWeight 2 := by
  have hw : Continuous spatialWeight := by
    have h : Continuous (fun x : Space3 => (1 + ‖x‖)^3) := by fun_prop
    exact h.inv₀ (fun x => by dsimp; positivity)
  apply (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).2
  have hi : Integrable (fun x : Space3 => (1 + ‖x‖) ^ (-(6 : ℝ))) :=
    integrable_one_add_norm (by norm_num [Space3])
  refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
  change (1 + ‖x‖) ^ (-(6 : ℝ)) = ‖spatialWeight x‖^2
  rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, Real.norm_eq_abs,
    abs_of_nonneg (spatialWeight_nonneg x)]
  unfold spatialWeight
  rw [inv_pow, ← pow_mul]

set_option maxHeartbeats 2000000 in
theorem force_slice_L2_bound {f : Space3 → ℝ → Space3} (hf : AdmissibleForce f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t, 0 ≤ t →
      MemLp (fun x => f x t) 2 ∧
      (eLpNorm (fun x => f x t) 2).toReal ≤ A / (1+t)^3 := by
  obtain ⟨C, hC, hbound⟩ := force_slice_pointwise hf
  let W : ℝ := (eLpNorm spatialWeight 2).toReal
  refine ⟨C * W, mul_nonneg hC ENNReal.toReal_nonneg, ?_⟩
  intro t ht
  let c : ℝ := C / (1+t)^3
  have hc : 0 ≤ c := div_nonneg hC (by positivity)
  have hmajor : ∀ᵐ x ∂volume, ‖f x t‖ ≤ ‖(c • spatialWeight) x‖ :=
    Filter.Eventually.of_forall fun x => by
      change ‖f x t‖ ≤ ‖c * spatialWeight x‖
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (spatialWeight_nonneg x))]
      simpa only [c, spatialWeight, div_eq_mul_inv] using hbound x t ht
  have hg : MemLp (c • spatialWeight) 2 volume := spatialWeight_memLp.const_smul c
  have hfmeas := (force_slice_continuous hf ht).aestronglyMeasurable (μ := volume)
  refine ⟨hg.mono hfmeas hmajor, ?_⟩
  calc
    _ ≤ (eLpNorm (c • spatialWeight) 2 volume).toReal :=
      ENNReal.toReal_mono hg.eLpNorm_lt_top.ne (eLpNorm_mono_ae hmajor)
    _ = c * W := by
      rw [eLpNorm_const_smul, ENNReal.toReal_mul]
      simp [W, Real.norm_eq_abs, abs_of_nonneg hc]
    _ = _ := by change C / (1+t)^3 * W = C * W / (1+t)^3; ring

theorem scalar_energy_bound {A : ℝ} (hA : 0 ≤ A) {E : ℝ → ℝ}
    (hn : ∀ t ≥ 0, 0 ≤ E t) (hc : ContinuousOn E (Ici 0))
    (hd : ∀ t > 0, DifferentiableAt ℝ E t)
    (he : ∀ t > 0, deriv E t ≤ 2 * (A / (1+t)^3) * Real.sqrt (E t)) :
    ∀ t ≥ 0, 1 + E t ≤ (1 + E 0) * Real.exp (A / 2) := by
  let B : ℝ → ℝ := fun t => (A / 2) / (1+t)^2
  let F : ℝ → ℝ := fun t => (1 + E t) * Real.exp (B t)
  have hB (x : ℝ) (hx : 0 ≤ x) : HasDerivAt B (-(A / (1+x)^3)) x := by
    have hp : 0 < 1 + x := by linarith
    have hden := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
    change HasDerivAt (fun s : ℝ => 1 + s) ((0 : ℝ) + 1) x at hden
    rw [zero_add] at hden
    have hq := (hasDerivAt_const x (A / 2)).div (hden.pow 2) (pow_ne_zero 2 hp.ne')
    change HasDerivAt B _ x at hq
    convert hq using 1 <;> first
      | rfl
      | (try norm_num [Pi.pow_apply]) <;> field_simp [hp.ne'] <;> ring
  have hF (x : ℝ) (hx : 0 < x) :
      HasDerivAt F (Real.exp (B x) * (deriv E x - A / (1+x)^3 * (1 + E x))) x := by
    have hu := (hasDerivAt_const x (1 : ℝ)).add (hd x hx).hasDerivAt
    change HasDerivAt (fun s : ℝ => 1 + E s) (0 + deriv E x) x at hu
    rw [zero_add] at hu
    have hprod := hu.mul ((Real.hasDerivAt_exp (B x)).comp x (hB x hx.le))
    change HasDerivAt F _ x at hprod
    convert hprod using 1 <;> first
      | rfl
      | (try dsimp only [Function.comp_apply]) <;> ring
  have hcB : ContinuousOn B (Ici 0) :=
    fun x hx => (hB x hx).continuousAt.continuousWithinAt
  have hcF : ContinuousOn F (Ici 0) :=
    (continuousOn_const.add hc).mul (Real.continuous_exp.comp_continuousOn hcB)
  have hanti : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hcF
    · intro x hx
      rw [interior_Ici] at hx
      exact (hF x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : 0 < x := hx
      rw [(hF x hx').deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      apply sub_nonpos.mpr
      have hs : 2 * Real.sqrt (E x) ≤ 1 + E x := by
        nlinarith [Real.sq_sqrt (hn x hx'.le), sq_nonneg (Real.sqrt (E x) - 1)]
      calc
        deriv E x ≤ 2 * (A / (1+x)^3) * Real.sqrt (E x) := he x hx'
        _ = A / (1+x)^3 * (2 * Real.sqrt (E x)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  intro t ht
  have hexp : 1 ≤ Real.exp (B t) := calc
    1 = Real.exp 0 := Real.exp_zero.symm
    _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [B]; positivity)
  calc
    1 + E t ≤ F t := by
      simpa only [F, mul_one] using
        mul_le_mul_of_nonneg_left hexp (show 0 ≤ 1 + E t by linarith [hn t ht])
    _ ≤ F 0 := hanti (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr ht) ht
    _ = _ := by simp [F, B]

noncomputable def kineticEnergy (v : Space3 → ℝ → Space3) (t : ℝ) : ℝ :=
  ∫ x : Space3, ‖v x t‖ ^ 2

theorem bounded_energy_of_energy_inequality {f v : Space3 → ℝ → Space3}
    (hf : AdmissibleForce f)
    (hc : ContinuousOn (kineticEnergy v) (Ici 0))
    (hd : ∀ t > 0, DifferentiableAt ℝ (kineticEnergy v) t)
    (he : ∀ t > 0, deriv (kineticEnergy v) t ≤
      2 * (eLpNorm (fun x => f x t) 2).toReal * Real.sqrt (kineticEnergy v t)) :
    ∃ M : ℝ, ∀ t ≥ 0, (∫ x : Space3, ‖v x t‖ ^ 2) < M := by
  obtain ⟨A, hA, hforce⟩ := force_slice_L2_bound hf
  have hn (t : ℝ) (_ht : 0 ≤ t) : 0 ≤ kineticEnergy v t := by
    unfold kineticEnergy
    exact integral_nonneg fun x => sq_nonneg _
  have heA (t : ℝ) (ht : 0 < t) :
      deriv (kineticEnergy v) t ≤ 2 * (A / (1+t)^3) * Real.sqrt (kineticEnergy v t) :=
    (he t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hforce t ht.le).2 (by norm_num)) (Real.sqrt_nonneg _))
  refine ⟨(1 + kineticEnergy v 0) * Real.exp (A / 2), ?_⟩
  intro t ht
  change kineticEnergy v t < _
  linarith only [scalar_energy_bound hA hn hc hd heA t ht]

end Problem

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Interval Laplacian

private abbrev RadE := EuclideanSpace ℝ (Fin 3)
private abbrev RadDom : Set (RadE × ℝ) := univ ×ˢ Ici 0

private theorem radial_endpoint_derivative
    {R : RadE → RadE} (hR : ContDiff ℝ 1 R)
    (hs : ∀ y a b, inner ℝ (fderiv ℝ R y a) b = inner ℝ (fderiv ℝ R y b) a)
    (x h : RadE) (s : ℝ) :
    HasDerivAt (fun r : ℝ => r * inner ℝ (R (r • x)) h)
      (inner ℝ (fderiv ℝ R (s • x) (s • h)) x + inner ℝ (R (s • x)) h) s := by
  have ha := ((hR.differentiable one_ne_zero (s • x)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).smul_const x))
  have hb := (hasDerivAt_id s).mul (ha.inner ℝ (hasDerivAt_const s h))
  simpa [Pi.mul_def, Function.comp_def, real_inner_smul_left, hs (s • x) h x,
    add_comm] using hb

private theorem radial_integral_diff
    {G : RadE × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (x : RadE) :
    HasFDerivAt (fun y => ∫ s in (0:ℝ)..1, G (y,s))
      (∫ s in (0:ℝ)..1, fderiv ℝ (fun y : RadE => G (y,s)) x) x ∧
    Continuous (fun s : ℝ => fderiv ℝ (fun y : RadE => G (y,s)) x) := by
  let L := ContinuousLinearMap.inl ℝ RadE ℝ
  have hp (y : RadE) (s : ℝ) : HasFDerivAt (fun z : RadE => (z,s)) L y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
  have hpart (y : RadE) (s : ℝ) :
      HasFDerivAt (fun z : RadE => G (z,s)) ((fderiv ℝ G (y,s)).comp L) y :=
    ((hG.differentiable one_ne_zero (y,s)).hasFDerivAt).comp y (hp y s)
  let D := fun z : RadE × ℝ => fderiv ℝ (fun y : RadE => G (y,z.2)) z.1
  have hD : Continuous D := by
    have he : D = fun z : RadE × ℝ => (fderiv ℝ G z).comp L :=
      funext fun z => (hpart z.1 z.2).fderiv
    rw [he]
    exact (hG.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have hDx (y : RadE) : Continuous (fun s : ℝ => D (y,s)) :=
    hD.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hD.continuousOn
  refine ⟨?_, hDx x⟩
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y s => G (y,s)) (F' := fun y s => D (y,s))
    (bound := fun _ => C) (Metric.closedBall_mem_nhds x zero_lt_one)
  · exact Filter.Eventually.of_forall fun y =>
      (hG.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hG.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hDx x).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun s hs y hy => hC (y,s) ⟨hy, ?_⟩
    rw [uIoc_of_le zero_le_one] at hs
    exact ⟨hs.1.le, hs.2⟩
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun s _ y _ => (hpart y s).differentiableAt.hasFDerivAt

theorem radial_pressure_hasGradientAt
    {R : RadE → RadE} (hR : ContDiff ℝ 1 R)
    (hs : ∀ y a b, inner ℝ (fderiv ℝ R y a) b = inner ℝ (fderiv ℝ R y b) a)
    (x : RadE) :
    HasGradientAt (fun y : RadE => ∫ s in (0:ℝ)..1, inner ℝ (R (s • y)) y) (R x) x := by
  let G := fun z : RadE × ℝ => inner ℝ (R (z.2 • z.1)) z.1
  have hG : ContDiff ℝ 1 G := (hR.comp (contDiff_snd.smul contDiff_fst)).inner ℝ contDiff_fst
  obtain ⟨hi,hc⟩ := radial_integral_diff hG x
  let D := fun s : ℝ => fderiv ℝ (fun y : RadE => G (y,s)) x
  suffices he : (∫ s in (0:ℝ)..1, D s) = (toDual ℝ RadE) (R x) by
    exact hasGradientAt_iff_hasFDerivAt.mpr (he ▸ hi)
  ext h
  let ev := ContinuousLinearMap.apply ℝ ℝ h
  change ev (∫ s in (0:ℝ)..1, D s) = inner ℝ (R x) h
  rw [← ev.intervalIntegral_comp_comm (hc.intervalIntegrable 0 1)]
  have he (s : ℝ) : ev (D s) =
      inner ℝ (fderiv ℝ R (s • x) (s • h)) x + inner ℝ (R (s • x)) h := by
    let path := fun r : ℝ => x + r • h
    have ht : HasDerivAt path h 0 := by
      have hh := (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const h)
      change HasDerivAt path (0 + (1:ℝ) • h) 0 at hh
      simpa only [zero_add, one_smul] using hh
    have hpath : path 0 = x := by simp [path]
    have hmap : ContDiff ℝ 1 (fun z : RadE => (z,s)) := contDiff_id.prodMk contDiff_const
    have hslice : DifferentiableAt ℝ (fun y : RadE => G (y,s)) x :=
      ((hG.comp hmap).differentiable one_ne_zero) x
    have ha := (show HasFDerivAt (fun y : RadE => G (y,s)) (D s) (path 0) by
      rw [hpath]; exact hslice.hasFDerivAt).comp_hasDerivAt 0 ht
    have hb := ((hR.differentiable one_ne_zero (s • path 0)).hasFDerivAt.comp_hasDerivAt 0
      (ht.const_smul s)).inner ℝ ht
    have hb' : HasDerivAt ((fun y : RadE => G (y,s)) ∘ path)
        (inner ℝ (R (s • path 0)) h + inner ℝ (fderiv ℝ R (s • path 0) (s • h)) (path 0)) 0 := hb
    simpa [ev, hpath, add_comm] using ha.unique hb'
  have hend (s : ℝ) : HasDerivAt (fun r : ℝ => r * inner ℝ (R (r • x)) h) (ev (D s)) s := by
    rw [he]
    exact radial_endpoint_derivative hR hs x h s
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun s _ => hend s) ((ev.continuous.comp hc).intervalIntegrable 0 1)

private theorem rad_slice_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : RadE × ℝ → F} (hg : ContDiffOn ℝ ∞ g RadDom) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (fun x : RadE => g (x,t)) := by
  have hm : MapsTo (fun x : RadE => (x,t)) univ RadDom := fun x _ => ⟨mem_univ _, ht⟩
  have hmap : ContDiffOn ℝ ∞ (fun x : RadE => (x,t)) univ :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  exact contDiffOn_univ.mp (hg.comp hmap hm)

private theorem radial_gradient_C1 {q : RadE → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ 1 (gradient q) := by
  let T : (RadE →L[ℝ] ℝ) →L[ℝ] RadE :=
    (toDual ℝ RadE).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hq' : ContDiff ℝ 1 (fderiv ℝ q) := hq.fderiv_right (by simp)
  change ContDiff ℝ 1 (T ∘ fderiv ℝ q)
  exact T.contDiff.comp hq'

theorem radial_gradient_symmetric {q : RadE → ℝ} (hq : ContDiff ℝ ∞ q) (y a b : RadE) :
    inner ℝ (fderiv ℝ (gradient q) y a) b = inner ℝ (fderiv ℝ (gradient q) y b) a := by
  let T : (RadE →L[ℝ] ℝ) →L[ℝ] RadE :=
    (toDual ℝ RadE).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hq' : ContDiff ℝ 1 (fderiv ℝ q) := hq.fderiv_right (by simp)
  have hG : HasFDerivAt (gradient q) (T.comp (fderiv ℝ (fderiv ℝ q) y)) y :=
    T.hasFDerivAt.comp y ((hq'.differentiable one_ne_zero y).hasFDerivAt)
  rw [hG.fderiv]
  change ((toDual ℝ RadE) ((toDual ℝ RadE).symm _)) b =
    ((toDual ℝ RadE) ((toDual ℝ RadE).symm _)) a
  simp only [LinearIsometryEquiv.apply_symm_apply]
  have hr : IsRCLikeNormedField ℝ := instIsRCLikeNormedField ℝ
  exact (hq.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness, hr])) a b

theorem radial_gauge_identity {q : RadE → ℝ} (hq : ContDiff ℝ ∞ q) (x : RadE) :
    (∫ s in (0:ℝ)..1, inner ℝ (gradient q (s • x)) x) = q x - q 0 := by
  have he (z : RadE) : inner ℝ (gradient q z) x = fderiv ℝ q z x := by
    change ((toDual ℝ RadE) ((toDual ℝ RadE).symm (fderiv ℝ q z))) x = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  simp_rw [he]
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => q (r • x)) (fderiv ℝ q (s • x) x) s := by
    have ha := ((hq.differentiable (by simp) (s • x)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).smul_const x))
    change HasDerivAt (fun r : ℝ => q (r • x)) (fderiv ℝ q (s • x) ((1:ℝ) • x)) s at ha
    simpa only [one_smul] using ha
  have hc : Continuous (fun s : ℝ => fderiv ℝ q (s • x) x) :=
    ((hq.continuous_fderiv (by simp)).comp
      (continuous_id.smul continuous_const)).clm_apply continuous_const
  simpa only [one_smul, zero_smul] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun s _ => hd s) (hc.intervalIntegrable 0 1)

noncomputable def momentumRad (nu : ℝ) (f v : RadE → ℝ → RadE) (x : RadE) (t : ℝ) : RadE :=
  nu • Δ (v · t) x + f x t - (derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t))

noncomputable def canonicalRadP (nu : ℝ) (f v : RadE → ℝ → RadE) (x : RadE) (t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..1, inner ℝ (momentumRad nu f v (s • x) t) x

theorem sol_momentum_eq {nu : ℝ} {u₀ : RadE → RadE} {f v : RadE → ℝ → RadE}
    {p : RadE → ℝ → ℝ} (H : NSGlobalSol nu u₀ f v p) {t : ℝ} (ht : 0 ≤ t) :
    (momentumRad nu f v · t) = gradient (p · t) := by
  funext x
  unfold momentumRad
  rw [H.equation x t ht]
  abel

theorem canonicalRadP_eq_of_sol {nu : ℝ} {u₀ : RadE → RadE} {f v : RadE → ℝ → RadE}
    {p : RadE → ℝ → ℝ} (H : NSGlobalSol nu u₀ f v p) (x : RadE) {t : ℝ} (ht : 0 ≤ t) :
    canonicalRadP nu f v x t = p x t - p 0 t := by
  exact (congrArg (fun R : RadE → RadE => ∫ s in (0:ℝ)..1, inner ℝ (R (s • x)) x)
    (sol_momentum_eq H ht)).trans (radial_gauge_identity (rad_slice_smooth H.pressure_smooth ht) x)

theorem canonicalRadP_smooth_of_sol {nu : ℝ} {u₀ : RadE → RadE} {f v : RadE → ℝ → RadE}
    {p : RadE → ℝ → ℝ} (H : NSGlobalSol nu u₀ f v p) :
    ContDiffOn ℝ ∞ (↿(canonicalRadP nu f v)) RadDom := by
  have hm : MapsTo (fun z : RadE × ℝ => ((0:RadE),z.2)) RadDom RadDom :=
    fun z hz => ⟨mem_univ _, hz.2⟩
  have hmap : ContDiffOn ℝ ∞ (fun z : RadE × ℝ => ((0:RadE),z.2)) RadDom :=
    (contDiff_const.prodMk contDiff_snd).contDiffOn
  have h0 : ContDiffOn ℝ ∞ (fun z : RadE × ℝ => p 0 z.2) RadDom :=
    H.pressure_smooth.comp hmap hm
  exact (H.pressure_smooth.sub h0).congr (fun z hz => canonicalRadP_eq_of_sol H z.1 hz.2)

structure RadialVelocityConditions (u₀ : RadE → RadE) (v : RadE → ℝ → RadE) : Prop where
  div_free : ∀ x, ∀ t ≥ 0, divR (v · t) x = 0
  initial_condition : ∀ x, v x 0 = u₀ x
  velocity_smooth : ContDiffOn ℝ ∞ (↿v) RadDom
  square_integrable : ∀ t ≥ 0, MemLp (‖v · t‖) 2
  bounded_energy : ∃ E : ℝ, ∀ t ≥ 0, (∫ x : RadE, ‖v x t‖ ^ 2) < E

theorem radial_pressure_elimination (nu : ℝ) (u₀ : RadE → RadE) (f v : RadE → ℝ → RadE) :
    (∃ p, NSGlobalSol nu u₀ f v p) ↔
      RadialVelocityConditions u₀ v ∧
      (∀ t ≥ 0, ContDiff ℝ 1 (momentumRad nu f v · t)) ∧
      (∀ t ≥ 0, ∀ y a b, inner ℝ (fderiv ℝ (momentumRad nu f v · t) y a) b =
          inner ℝ (fderiv ℝ (momentumRad nu f v · t) y b) a) ∧
      ContDiffOn ℝ ∞ (↿(canonicalRadP nu f v)) RadDom := by
  constructor
  · rintro ⟨p,H⟩
    refine ⟨⟨H.div_free,H.initial_condition,H.velocity_smooth,H.square_integrable,H.bounded_energy⟩,
      ?_, ?_, canonicalRadP_smooth_of_sol H⟩
    · intro t ht
      rw [sol_momentum_eq H ht]
      exact radial_gradient_C1 (rad_slice_smooth H.pressure_smooth ht)
    · intro t ht y a b
      rw [sol_momentum_eq H ht]
      exact radial_gradient_symmetric (rad_slice_smooth H.pressure_smooth ht) y a b
  · rintro ⟨hV,hC,hS,hQ⟩
    refine ⟨canonicalRadP nu f v, ⟨?_,hV.div_free,hV.initial_condition,hV.velocity_smooth,
      hQ,hV.square_integrable,hV.bounded_energy⟩⟩
    intro x t ht
    have hg : gradient (canonicalRadP nu f v · t) x = momentumRad nu f v x t :=
      (radial_pressure_hasGradientAt (hC t ht) (hS t ht) x).gradient
    rw [hg]
    unfold momentumRad
    abel



end Problem
