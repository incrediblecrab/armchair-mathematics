```lean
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
```
