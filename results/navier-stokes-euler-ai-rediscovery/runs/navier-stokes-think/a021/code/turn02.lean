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

-- library carried over from navier-stokes-v3-r1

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

open Set MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace Laplacian Interval

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

theorem shrinking_profile_vortex_loop_bound
    {f : V₃ → ℝ → V₃} (hf : AdmissibleForce f) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (U : V₃ → V₃) (q : V₃ → ℝ) (γ : ℝ → V₃)
        (c b : V₃) (ν k r t : ℝ),
        ContDiff ℝ 1 U → ContDiff ℝ 1 q → ContDiff ℝ 1 γ →
        γ 1 = γ 0 → 0 ≤ r → 0 ≤ t →
        (∀ s e, ⟪fderiv ℝ U (γ s) e, deriv γ s⟫_ℝ =
          ⟪e, fderiv ℝ U (γ s) (deriv γ s)⟫_ℝ) →
        (∀ y, k • U y + fderiv ℝ U y (k • y + U y + b) =
          ν • Δ U y - gradient q y + r ^ 3 • f (c + r • y) t) →
        |∫ s in (0 : ℝ)..1, ⟪ν • Δ U (γ s), deriv γ s⟫_ℝ| ≤
          r ^ 3 * C * ∫ s in (0 : ℝ)..1, ‖deriv γ s‖ := by
  obtain ⟨C, hC⟩ := hf.decay 0 0
  have hbound (x : V₃) (t : ℝ) (ht : 0 ≤ t) : ‖f x t‖ ≤ C := by
    have hx : ‖(↿f) (x, t)‖ ≤ C := by simpa using hC x t ht
    change ‖f x t‖ ≤ C at hx
    exact hx
  refine ⟨C, (norm_nonneg _).trans (hbound 0 0 le_rfl), ?_⟩
  intro U q γ c b ν k r t hU hq hγ hclosed hr ht hω hbal
  let W : ℝ → V₃ := fun s => U (γ s)
  let A : ℝ → V₃ := ((k • γ) + (fun _ : ℝ => b)) + (1 / 2 : ℝ) • W
  let H : ℝ → ℝ := fun s => ⟪A s, W s⟫_ℝ + q (γ s)
  let G : ℝ → ℝ := fun s => ⟪r ^ 3 • f (c + r • γ s) t, deriv γ s⟫_ℝ
  have hW : ContDiff ℝ 1 W := hU.comp hγ
  have hA : ContDiff ℝ 1 A := by
    change ContDiff ℝ 1 (fun s => k • γ s + b + (1 / 2 : ℝ) • W s)
    fun_prop
  have hAW : ContDiff ℝ 1 (fun s => ⟪A s, W s⟫_ℝ) := by
    first
    | exact hA.inner hW
    | exact hA.inner ℝ hW
    | exact contDiff_inner.comp (hA.prodMk hW)
    | exact isBoundedBilinearMap_inner.contDiff.comp (hA.prodMk hW)
  have hH : ContDiff ℝ 1 H := hAW.add (hq.comp hγ)
  have hdH : Continuous (deriv H) := by
    first | exact hH.continuous_deriv (by norm_num) | exact (contDiff_one_iff_deriv.mp hH).2
  have hdγ : Continuous (deriv γ) := by
    first | exact hγ.continuous_deriv (by norm_num) | exact (contDiff_one_iff_deriv.mp hγ).2
  have hslice : Continuous (fun x : V₃ => f x t) := by
    first
    | exact _root_.Problem.Problem.force_slice_continuous hf ht
    | exact _root_.Problem.force_slice_continuous hf ht
  have hfc : Continuous (fun s => f (c + r • γ s) t) :=
    hslice.comp (continuous_const.add (hγ.continuous.const_smul r))
  have hG : Continuous G := by
    first
    | exact (hfc.const_smul (r ^ 3)).inner hdγ
    | exact continuous_inner.comp ((hfc.const_smul (r ^ 3)).prodMk hdγ)
  have hgrad (x z : V₃) : fderiv ℝ q x z = ⟪gradient q x, z⟫_ℝ := by
    change (fderiv ℝ q x) z =
      ((toDual ℝ V₃) ((toDual ℝ V₃).symm (fderiv ℝ q x))) z
    simp
  have hid : (fun s => ⟪ν • Δ U (γ s), deriv γ s⟫_ℝ) =
      fun s => deriv H s - G s := by
    funext s
    let d := fderiv ℝ U (γ s) (deriv γ s)
    have hg := (hγ.differentiable (by norm_num) s).hasDerivAt
    have hw : HasDerivAt W d s :=
      (hU.differentiable (by norm_num) (γ s)).hasFDerivAt.comp_hasDerivAt s hg
    have ha : HasDerivAt A (k • deriv γ s + (1 / 2 : ℝ) • d) s := by
      have h := ((hg.const_smul k).add (hasDerivAt_const s b)).add
        (hw.const_smul (1 / 2 : ℝ))
      simp only [add_zero] at h
      exact h
    have hi : HasDerivAt (fun u => ⟪A u, W u⟫_ℝ)
        (⟪A s, d⟫_ℝ + ⟪k • deriv γ s + (1 / 2 : ℝ) • d, W s⟫_ℝ) s := by
      first
      | exact ha.inner ℝ hw
      | exact ha.inner hw
      | simpa only [add_comm] using ha.inner ℝ hw
      | simpa only [add_comm] using ha.inner hw
    have hp := (hq.differentiable (by norm_num) (γ s)).hasFDerivAt.comp_hasDerivAt s hg
    have hder : deriv H s = _ := (hi.add hp).deriv
    rw [hder]
    have hb := congrArg (fun z : V₃ => ⟪z, deriv γ s⟫_ℝ) (hbal (γ s))
    simp only [A, W, G, d, Pi.add_apply, Pi.smul_apply, inner_add_left, inner_sub_left,
      real_inner_smul_left, hω s, hgrad, real_inner_comm (deriv γ s) (U (γ s)),
      real_inner_comm (fderiv ℝ U (γ s) (deriv γ s)) (U (γ s))] at hb ⊢
    linarith only [hb]
  have hzero : (∫ s in (0 : ℝ)..1, deriv H s) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (hH.differentiable (by norm_num) s).hasDerivAt)
      (hdH.intervalIntegrable 0 1)]
    simp only [H, A, W, Pi.add_apply, Pi.smul_apply, hclosed, sub_self]
  calc
    |∫ s in (0 : ℝ)..1, ⟪ν • Δ U (γ s), deriv γ s⟫_ℝ| =
        |∫ s in (0 : ℝ)..1, G s| := by
          rw [hid, intervalIntegral.integral_sub (hdH.intervalIntegrable 0 1)
            (hG.intervalIntegrable 0 1), hzero, zero_sub, abs_neg]
    _ ≤ ∫ s in (0 : ℝ)..1, ‖G s‖ := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm (f := G) (by norm_num : (0 : ℝ) ≤ 1))
    _ ≤ ∫ s in (0 : ℝ)..1, r ^ 3 * C * ‖deriv γ s‖ := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hG.norm.intervalIntegrable 0 1)
        ((continuous_const.mul hdγ.norm).intervalIntegrable 0 1)
      intro s _
      calc
        ‖G s‖ ≤ ‖r ^ 3 • f (c + r • γ s) t‖ * ‖deriv γ s‖ := by
          simpa only [G, Real.norm_eq_abs] using
            abs_real_inner_le_norm (r ^ 3 • f (c + r • γ s) t) (deriv γ s)
        _ ≤ _ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr 3)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hbound _ t ht) (pow_nonneg hr 3)) (norm_nonneg _)
    _ = _ := by rw [intervalIntegral.integral_const_mul]



end Problem
