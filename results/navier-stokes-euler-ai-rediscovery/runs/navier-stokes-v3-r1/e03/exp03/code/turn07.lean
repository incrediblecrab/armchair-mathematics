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

open Set Filter Metric InnerProductSpace MeasureTheory
open scoped Topology Laplacian

namespace BalancedScreen

private abbrev X := EuclideanSpace ℝ (Fin 3)

theorem second_nonpos_at_line_max {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hm : IsLocalMax g 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra! h
  have h₁ : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have h₂ : Continuous (deriv (deriv g)) :=
    (show ContDiff ℝ 0 (deriv (deriv g)) from h₁.deriv').continuous
  have he : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < deriv (deriv g) x :=
    h₂.continuousAt.eventually (Ioi_mem_nhds h)
  have he' : ∀ᶠ x in 𝓝 (0 : ℝ), g x ≤ g 0 := hm
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (he.and he')
  have hr' : 0 < r / 2 := half_pos hr
  have hs {x : ℝ} (hx : x ∈ Icc 0 (r / 2)) : x ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    linarith [hx.2]
  have h0 : (0 : ℝ) ∈ Icc 0 (r / 2) := ⟨le_rfl, hr'.le⟩
  have hend : r / 2 ∈ Icc 0 (r / 2) := ⟨hr'.le, le_rfl⟩
  have hm₁ : StrictMonoOn (deriv g) (Icc 0 (r / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) h₁.continuous.continuousOn
    intro x hx
    exact (hball (hs (interior_subset hx))).1
  have hm₂ : StrictMonoOn g (Icc 0 (r / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) hg.continuous.continuousOn
    intro x hx
    have hx' := interior_subset hx
    rw [interior_Icc] at hx
    simpa only [hm.deriv_eq_zero] using hm₁ h0 hx' hx.1
  exact (not_lt_of_ge (hball (hs hend)).2) (hm₂ h0 hend hr')

theorem second_along_line {g : X → ℝ} (hg : ContDiff ℝ 2 g) (x v : X) :
    deriv (deriv (fun t : ℝ => g (x + t • v))) 0 =
      (fderiv ℝ (fderiv ℝ g) x v) v := by
  let c : ℝ → X := fun t => x + t • v
  have hc (t : ℝ) : HasDerivAt c v t := by
    have hl : HasDerivAt (fun s : ℝ => s • v) v t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const v
    exact hl.const_add x
  have h₁ : deriv (fun t => g (c t)) = fun t => fderiv ℝ g (c t) v := by
    funext t
    exact ((hg.differentiable (by norm_num) (c t)).hasFDerivAt.comp_hasDerivAt t (hc t)).deriv
  have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have h₂ := (hg'.differentiable (by norm_num) (c 0)).hasFDerivAt.comp_hasDerivAt 0 (hc 0)
  have h₃ := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 h₂
  change deriv (deriv (fun t => g (c t))) 0 = _
  rw [h₁]
  simpa [c, Function.comp_def] using h₃.deriv

theorem hessian_nonpos_at_max {g : X → ℝ} (hg : ContDiff ℝ 2 g)
    {x : X} (hm : IsLocalMax g x) (v : X) :
    (fderiv ℝ (fderiv ℝ g) x v) v ≤ 0 := by
  rw [← second_along_line hg]
  have hm₀ : IsLocalMax g (x + (0 : ℝ) • v) := by simpa using hm
  have hc : ContDiff ℝ 2 (fun t : ℝ => x + t • v) := by fun_prop
  exact second_nonpos_at_line_max (hg.comp hc)
    (hm₀.comp_continuous (g := fun t : ℝ => x + t • v) (b := 0) hc.continuous.continuousAt)

noncomputable def driftTrace (g : X → ℝ) (x b : X) : ℝ :=
  (∑ i : Fin 3, (fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1))
    (EuclideanSpace.single i 1)) - fderiv ℝ g x b

theorem driftTrace_at_max {g : X → ℝ} (hg : ContDiff ℝ 2 g)
    {x : X} (hm : IsLocalMax g x) (b : X) : driftTrace g x b ≤ 0 := by
  unfold driftTrace
  rw [hm.fderiv_eq_zero, ContinuousLinearMap.zero_apply, sub_zero]
  exact Finset.sum_nonpos fun i _ => hessian_nonpos_at_max hg hm (EuclideanSpace.single i 1)

theorem driftTrace_add_smul {g h : X → ℝ} (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 2 h) (a : ℝ) (x b : X) :
    driftTrace (g + a • h) x b = driftTrace g x b + a * driftTrace h x b := by
  have dg := hg.differentiable (by norm_num)
  have dh := hh.differentiable (by norm_num)
  have dg' := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have dh' := (hh.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have heq : fderiv ℝ (g + a • h) = fderiv ℝ g + a • fderiv ℝ h := by
    funext y
    change _ = fderiv ℝ g y + a • fderiv ℝ h y
    rw [fderiv_add (dg y) ((dh y).const_smul a), fderiv_const_smul (dh y)]
  unfold driftTrace
  rw [heq, fderiv_add (dg' x) ((dh' x).const_smul a), fderiv_const_smul (dh' x)]
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private noncomputable def barrier (k R : ℝ) (x : X) := Real.exp (k * (x 0 - R))

private theorem barrier_smooth (k R : ℝ) : ContDiff ℝ 2 (barrier k R) := by
  let l := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  change ContDiff ℝ 2 (fun x : X => Real.exp (k * (l x - R)))
  fun_prop

private theorem barrier_hasFDeriv (k R : ℝ) (x : X) :
    HasFDerivAt (barrier k R)
      (Real.exp (k * (x 0 - R)) • (k • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0)) x := by
  let l := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  have hl := (l.hasFDerivAt (x := x)).sub_const R
  exact (Real.hasDerivAt_exp _).comp_hasFDerivAt x (hl.const_smul k)

private theorem barrier_second (k R : ℝ) (x v : X) :
    (fderiv ℝ (fderiv ℝ (barrier k R)) x v) v =
      (k * v 0)^2 * barrier k R x := by
  let l := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  have heq : fderiv ℝ (barrier k R) = fun z => barrier k R z • (k • l) :=
    funext fun z => (barrier_hasFDeriv k R z).fderiv
  have hh := (barrier_hasFDeriv k R x).smul_const (k • l)
  rw [heq, hh.fderiv]
  simp [l, barrier, smul_eq_mul] <;> ring

private theorem driftTrace_barrier (k R : ℝ) (x b : X) :
    driftTrace (barrier k R) x b = k * (k - b 0) * barrier k R x := by
  unfold driftTrace
  simp only [barrier_second]
  rw [(barrier_hasFDeriv k R x).fderiv]
  simp [Fin.sum_univ_succ, EuclideanSpace.single_apply, smul_eq_mul, barrier] <;> ring

private theorem coord_le_norm (z : X) : z 0 ≤ ‖z‖ :=
  (le_abs_self _).trans (PiLp.norm_apply_le z 0)

theorem drift_maximum {H : X → ℝ} {b : X → X}
    (hH : ContDiff ℝ 2 H) (hb : Continuous b)
    (hdec : ∀ a : ℝ, 0 < a → ∃ R : ℝ, ∀ x : X, R ≤ ‖x‖ → H x ≤ a)
    (hsub : ∀ x, 0 ≤ driftTrace H x (b x)) : ∀ x, H x ≤ 0 := by
  intro x
  by_contra! hpos
  obtain ⟨r, hr⟩ := hdec (H x / 2) (by linarith)
  let R := max r (‖x‖ + 1)
  have hxR : ‖x‖ < R := lt_of_lt_of_le (by linarith : ‖x‖ < ‖x‖ + 1) (le_max_right ..)
  have hxmem : x ∈ closedBall (0 : X) R := by simpa [mem_closedBall] using hxR.le
  have compact := isCompact_closedBall (0 : X) R
  obtain ⟨B, hB⟩ := compact.bddAbove_image hb.norm.continuousOn
  let k := max B 0 + 1
  have hk : 0 < k := by dsimp [k]; linarith [le_max_right B 0]
  have hkB : B < k := by dsimp [k]; linarith [le_max_left B 0]
  let ε := H x / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  let G := H + ε • barrier k R
  have hG : ContDiff ℝ 2 G := hH.add (contDiff_const.mul (barrier_smooth k R))
  obtain ⟨z, hz, hm⟩ := compact.exists_isMaxOn ⟨x, hxmem⟩ hG.continuous.continuousOn
  have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall] using hz
  have hin : ‖z‖ < R := by
    by_contra! hout
    have hbnd := hr z ((le_max_left r (‖x‖ + 1)).trans hout)
    have hφ : barrier k R z ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr ((coord_le_norm z).trans hzR)))
    have hxz : H x + ε * barrier k R x ≤ H z + ε * barrier k R z := hm hxmem
    have h₁ := mul_le_mul_of_nonneg_left hφ hε.le
    have h₂ := mul_nonneg hε.le (Real.exp_pos (k * (x 0 - R))).le
    change 0 ≤ ε * barrier k R x at h₂
    have hεeq : ε = H x / 4 := rfl
    linarith
  have hopen : ball (0 : X) R ∈ 𝓝 z :=
    isOpen_ball.mem_nhds (by simpa [mem_ball] using hin)
  have hlocal := hm.isLocalMax (mem_of_superset hopen ball_subset_closedBall)
  have hle := driftTrace_at_max hG hlocal (b z)
  change driftTrace (H + ε • barrier k R) z (b z) ≤ 0 at hle
  rw [driftTrace_add_smul hH (barrier_smooth k R), driftTrace_barrier] at hle
  have hnorm : ‖b z‖ ≤ B := hB ⟨z, hz, rfl⟩
  have hdiff : 0 < k - (b z) 0 := sub_pos.mpr
    (lt_of_le_of_lt ((coord_le_norm (b z)).trans hnorm) hkB)
  have hstrict := mul_pos hε (mul_pos (mul_pos hk hdiff) (Real.exp_pos (k * (z 0 - R))))
  change 0 < ε * (k * (k - (b z) 0) * barrier k R z) at hstrict
  linarith [hsub z]

theorem pressure_moment_obstruction {H : X → ℝ} {b : X → X} {E : ℝ}
    (hH : ContDiff ℝ 2 H) (hb : Continuous b)
    (hdec : ∀ a : ℝ, 0 < a → ∃ R : ℝ, ∀ x : X, R ≤ ‖x‖ → H x ≤ a)
    (hsub : ∀ x, 0 ≤ driftTrace H x (b x))
    (hmoment : (∫ x, H x) = E / 6) : E ≤ 0 := by
  have hi : (∫ x, H x) ≤ 0 := integral_nonpos (drift_maximum hH hb hdec hsub)
  linarith

end BalancedScreen



end Problem
