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

namespace WindowCone

open scoped RealInnerProductSpace
open InnerProductSpace MeasureTheory Filter Set

abbrev X := EuclideanSpace ℝ (Fin 3)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def energy (v w : Ω → X) (z : Ω) : ℝ :=
  ‖v z‖^2 + ‖w z‖^2

noncomputable def axial (a : X) (v w : Ω → X) (z : Ω) : ℝ :=
  ⟪a,v z⟫_ℝ^2 + ⟪a,w z⟫_ℝ^2

theorem transverse_axial_bound (a n w : X) (ha : ‖a‖ = 1) (hn : ‖n‖ = 1)
    (hw : ⟪n,w⟫_ℝ = 0) :
    ⟪a,w⟫_ℝ^2 ≤ (1 - ⟪a,n⟫_ℝ^2) * ‖w‖^2 := by
  let q := a - ⟪a,n⟫_ℝ • n
  have hq : ‖q‖^2 = 1 - ⟪a,n⟫_ℝ^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [q, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm n a, real_inner_self_eq_norm_sq, ha,
      norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hpair : ⟪q,w⟫_ℝ = ⟪a,w⟫_ℝ := by
    simp [q, inner_sub_left, real_inner_smul_left, hw]
  have hle := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm q w) 2
  rwa [hpair, sq_abs, mul_pow, hq] at hle

theorem axial_integrable {v w : Ω → X} (hv : AEStronglyMeasurable v μ)
    (hw : AEStronglyMeasurable w μ) (he : Integrable (energy v w) μ)
    {a : X} (ha : ‖a‖ = 1) : Integrable (axial a v w) μ := by
  apply he.mono'
  · unfold axial
    fun_prop
  · filter_upwards with z
    have H (x : X) : ⟪a,x⟫_ℝ^2 ≤ ‖x‖^2 := by
      simpa only [sq_abs, ha, one_mul] using
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a x) 2
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ axial a v w z by unfold axial; positivity)]
    exact add_le_add (H _) (H _)

theorem energy_of_equal_axial {v w : Ω → X} (hv : AEStronglyMeasurable v μ)
    (hw : AEStronglyMeasurable w μ) (he : Integrable (energy v w) μ) {c : ℝ}
    (hu : ∀ a : X, ‖a‖ = 1 → (∫ z, axial a v w z ∂μ) = c) :
    (∫ z, energy v w z ∂μ) = 3 * c := by
  let b : OrthonormalBasis (Fin 3) ℝ X := EuclideanSpace.basisFun _ _
  have parseval (x : X) : ‖x‖^2 = ∑ i, ⟪b i,x⟫_ℝ^2 := by
    have hcoeff (i : Fin 3) : (b.repr x) i = ⟪b i,x⟫_ℝ := by
      first
      | exact OrthonormalBasis.repr_apply_apply b x i
      | calc
          _ = ⟪b i, ∑ j, (b.repr x) j • b j⟫_ℝ := by
            simp [inner_sum, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
          _ = _ := congrArg (fun y : X => ⟪b i,y⟫_ℝ) (b.sum_repr x)
    calc
      _ = ⟪x,x⟫_ℝ := (real_inner_self_eq_norm_sq x).symm
      _ = ⟪∑ i, (b.repr x) i • b i,x⟫_ℝ :=
        congrArg (fun y : X => ⟪y,x⟫_ℝ) (b.sum_repr x).symm
      _ = _ := by simp only [sum_inner, real_inner_smul_left, hcoeff, pow_two]
  have hb (i : Fin 3) := b.orthonormal.norm_eq_one i
  have hi (i : Fin 3) := axial_integrable hv hw he (hb i)
  have hc (i : Fin 3) := hu (b i) (hb i)
  calc
    _ = ∫ z, ∑ i, axial (b i) v w z ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [energy, axial, Finset.sum_add_distrib, ← parseval]
    _ = ∑ i, ∫ z, axial (b i) v w z ∂μ := by
      first
      | exact integral_finsetSum _ (fun i _ => hi i)
      | exact integral_finset_sum _ (fun i _ => hi i)
      | simp only [Fin.sum_univ_three]
        rw [integral_add ((hi 0).add (hi 1)) (hi 2), integral_add (hi 0) (hi 1)]
    _ = _ := by simp [hc] <;> ring

theorem cone_leakage {v w dir : Ω → X} (hv : AEStronglyMeasurable v μ)
    (hw : AEStronglyMeasurable w μ) (he : Integrable (energy v w) μ)
    (a : X) (ha : ‖a‖ = 1) (κ : ℝ) (outside : Set Ω) (hs : MeasurableSet outside)
    (hn : ∀ᵐ z ∂μ, ‖dir z‖ = 1)
    (hperp : ∀ᵐ z ∂μ, ⟪dir z,v z⟫_ℝ = 0 ∧ ⟪dir z,w z⟫_ℝ = 0)
    (hcone : ∀ᵐ z ∂μ, z ∉ outside → 1 - ⟪a,dir z⟫_ℝ^2 ≤ κ)
    (hbalance : (∫ z, axial a v w z ∂μ) = (∫ z, energy v w z ∂μ) / 3) :
    (1 / 3 - κ) * (∫ z, energy v w z ∂μ) ≤
      (1 - κ) * (∫ z in outside, energy v w z ∂μ) := by
  classical
  have hbound : ∀ᵐ z ∂μ, axial a v w z ≤
      κ * energy v w z + (1-κ) * outside.indicator (energy v w) z := by
    filter_upwards [hn, hperp, hcone] with z hunit horth hc
    have hE : 0 ≤ energy v w z := by unfold energy; positivity
    have hp : axial a v w z ≤ (1 - ⟪a,dir z⟫_ℝ^2) * energy v w z := by
      unfold axial energy
      rw [mul_add]
      exact add_le_add (transverse_axial_bound _ _ _ ha hunit horth.1)
        (transverse_axial_bound _ _ _ ha hunit horth.2)
    by_cases hz : z ∈ outside
    · rw [indicator_of_mem hz]
      calc
        _ ≤ (1 - ⟪a,dir z⟫_ℝ^2) * energy v w z := hp
        _ ≤ 1 * energy v w z :=
          mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _)) hE
        _ = _ := by ring
    · rw [indicator_of_notMem hz, mul_zero, add_zero]
      exact hp.trans (mul_le_mul_of_nonneg_right (hc hz) hE)
  have hval : (∫ z, axial a v w z ∂μ) ≤ κ * (∫ z, energy v w z ∂μ) +
      (1-κ) * (∫ z in outside, energy v w z ∂μ) := calc
    _ ≤ ∫ z, κ * energy v w z + (1-κ) * outside.indicator (energy v w) z ∂μ :=
      integral_mono_ae (axial_integrable hv hw he ha)
        ((he.const_mul κ).add ((he.indicator hs).const_mul (1-κ))) hbound
    _ = _ := by
      rw [integral_add (he.const_mul κ) ((he.indicator hs).const_mul (1-κ)),
        integral_const_mul, integral_const_mul, integral_indicator hs]
  rw [hbalance] at hval
  linarith only [hval]

end WindowCone



end Problem
