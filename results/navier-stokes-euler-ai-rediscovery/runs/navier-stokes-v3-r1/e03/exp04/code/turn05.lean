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

open Set Filter Topology
namespace Zoom

abbrev X := EuclideanSpace ℝ (Fin 3)

noncomputable def skew (g : X → X) (x a b : X) : ℝ :=
  inner ℝ b (fderiv ℝ g x a) - inner ℝ a (fderiv ℝ g x b)

theorem force_spatial_derivative_bound {f : X → ℝ → X} (hf : AdmissibleForce f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, 0 ≤ t → ∀ a : X,
      ‖fderiv ℝ (f · t) x a‖ ≤ C * ‖a‖ := by
  obtain ⟨C, hC⟩ := hf.decay 1 0
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x t ht a
  let S : Set (X × ℝ) := univ ×ˢ Ici 0
  have hm : (x,t) ∈ S := ⟨mem_univ _, ht⟩
  have hu : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  let D := fderivWithin ℝ (↿f) S (x,t)
  have hD : ‖D‖ ≤ C := by
    have h := hC x t ht
    rw [norm_iteratedFDerivWithin_one _ (hu _ hm)] at h
    simpa [D, S] using h
  have hd : HasFDerivWithinAt (↿f) D S (x,t) :=
    (hf.smooth.differentiableOn (by simp) _ hm).hasFDerivWithinAt
  have hi := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk
    (show HasFDerivAt (fun _ : X => t) (0 : X →L[ℝ] ℝ) x from hasFDerivAt_const ..)
  have hmap : MapsTo (fun z : X => (z,t)) univ S := fun z _ => ⟨mem_univ _, ht⟩
  have hcomp := hd.comp (s := (univ : Set X)) x hi.hasFDerivWithinAt hmap
  have heq : fderiv ℝ (f · t) x =
      D.comp ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] ℝ)) :=
    (hasFDerivWithinAt_univ.mp hcomp).fderiv
  rw [heq]
  calc
    ‖D (a,0)‖ ≤ ‖D‖ * ‖(a,(0 : ℝ))‖ := D.le_opNorm _
    _ ≤ max C 0 * ‖a‖ := by
      simpa using mul_le_mul_of_nonneg_right (hD.trans (le_max_left C 0)) (norm_nonneg a)

theorem force_skew_bound {f : X → ℝ → X} (hf : AdmissibleForce f) (a b : X) :
    ∃ M : ℝ, ∀ x t, 0 ≤ t → |skew (f · t) x a b| ≤ M := by
  obtain ⟨C, _, hC⟩ := force_spatial_derivative_bound hf
  refine ⟨‖b‖ * (C * ‖a‖) + ‖a‖ * (C * ‖b‖), ?_⟩
  intro x t ht
  apply (abs_sub _ _).trans
  exact add_le_add
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC x t ht a) (norm_nonneg b)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC x t ht b) (norm_nonneg a)))

theorem scaled_force_skew_zero {I : Type*} {l : Filter I}
    {f : X → ℝ → X} (hf : AdmissibleForce f) (a b : X)
    (z : I → X) {t s : I → ℝ} (ht : ∀ᶠ i in l, 0 ≤ t i)
    (hs : Tendsto s l (𝓝 0)) :
    Tendsto (fun i => s i ^ 2 * skew (fun x => f x (t i)) (z i) a b) l (𝓝 0) := by
  obtain ⟨M, hM⟩ := force_skew_bound hf a b
  have hm : Tendsto (fun i => s i ^ 2 * M) l (𝓝 0) := by
    simpa using (hs.pow 2).mul_const M
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht, (tendsto_order.mp hm).2 ε hε] with i hi he
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (hM _ _ hi) (sq_nonneg _)).trans_lt he

theorem drift_limit {I : Type*} {l : Filter I}
    {d r F : I → ℝ} {q : ℝ}
    (hbal : ∀ᶠ i in l, d i + r i = F i)
    (hr : Tendsto r l (𝓝 q)) (hF : Tendsto F l (𝓝 0)) :
    Tendsto d l (𝓝 (-q)) := by
  have h : (fun i => F i - r i) =ᶠ[l] d := by
    filter_upwards [hbal] with i hi
    linarith
  simpa using (hF.sub hr).congr' h

theorem derivative_limit_zero {g : ℝ → ℝ} {q L τ₀ : ℝ}
    (hg : ∀ x, τ₀ < x → DifferentiableAt ℝ g x)
    (hv : Tendsto g atTop (𝓝 q)) (hd : Tendsto (deriv g) atTop (𝓝 L)) :
    L = 0 := by
  have hshift : Tendsto (fun t : ℝ => t + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hz : Tendsto (fun t : ℝ => g (t+1) - g t) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hv.comp hshift).sub hv
  have hL : Tendsto (fun t : ℝ => g (t+1) - g t) atTop (𝓝 L) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp hd) ε hε)
    filter_upwards [eventually_ge_atTop (max N (τ₀+1))] with x hx
    have hx₀ : τ₀ < x := by linarith [le_max_right N (τ₀+1)]
    obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope g (show x < x+1 by linarith)
      (fun z hz => (hg z (hx₀.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => (hg z (hx₀.trans hz.1)).differentiableWithinAt)
    have hh := hN c ((le_max_left N (τ₀+1)).trans (hx.trans hc.1.le))
    rwa [he, show x+1-x=1 by ring, div_one] at hh
  exact tendsto_nhds_unique hL hz

theorem full_limit_screen {f : X → ℝ → X} (hf : AdmissibleForce f)
    (a b : X) (z : ℝ → X) {t s g r : ℝ → ℝ} {τ₀ u q : ℝ}
    (ht : ∀ᶠ τ in atTop, 0 ≤ t τ) (hs : Tendsto s atTop (𝓝 0))
    (hbal : ∀ᶠ τ in atTop,
      deriv g τ + r τ = s τ ^ 2 * skew (fun x => f x (t τ)) (z τ) a b)
    (hg : ∀ τ, τ₀ < τ → DifferentiableAt ℝ g τ)
    (hu : Tendsto g atTop (𝓝 u)) (hq : Tendsto r atTop (𝓝 q)) :
    q = 0 := by
  have h := derivative_limit_zero hg hu
    (drift_limit hbal hq (scaled_force_skew_zero hf a b z ht hs))
  linarith

end Zoom



end Problem
