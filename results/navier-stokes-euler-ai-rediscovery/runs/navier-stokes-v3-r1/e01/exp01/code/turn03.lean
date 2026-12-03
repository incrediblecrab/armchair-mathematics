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


namespace Viscosity

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev H : Set (X × ℝ) := Set.univ ×ˢ Set.Ici 0

private theorem finite_le_infty (m : ℕ) : (m : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem spaceSlice {w : X → ℝ → Y} (hw : ContDiffOn ℝ ∞ (↿w) H)
    {s : ℝ} (hs : 0 ≤ s) : ContDiff ℝ ∞ (fun x => w x s) := by
  let i : X → X × ℝ := fun x => (x, s)
  have hi : ContDiff ℝ ∞ i := by dsimp [i]; fun_prop
  have hm : MapsTo i univ H := fun x _ => ⟨mem_univ _, hs⟩
  exact contDiffOn_univ.mp (hw.comp hi.contDiffOn hm)

theorem timeSlice {w : X → ℝ → Y} (hw : ContDiffOn ℝ ∞ (↿w) H)
    (x : X) : ContDiffOn ℝ ∞ (w x) (Ici 0) := by
  let i : ℝ → X × ℝ := fun t => (x, t)
  have hi : ContDiff ℝ ∞ i := by dsimp [i]; fun_prop
  have hm : MapsTo i (Ici 0) H := fun t ht => ⟨mem_univ _, ht⟩
  exact hw.comp hi.contDiffOn hm

theorem smoothScaled {w : X → ℝ → Y} (hw : ContDiffOn ℝ ∞ (↿w) H)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    ContDiffOn ℝ ∞ (fun z : X × ℝ => b • w z.1 (a * z.2)) H := by
  let i : X × ℝ → X × ℝ := fun z => (z.1, a * z.2)
  have hi : ContDiff ℝ ∞ i := by dsimp [i]; fun_prop
  have hm : MapsTo i H H := fun z hz => ⟨mem_univ _, mul_nonneg ha hz.2⟩
  exact contDiffOn_const.smul (hw.comp hi.contDiffOn hm)

theorem scaleFDeriv {w : X → Y} {x : X} (a : ℝ) (h : DifferentiableAt ℝ w x) :
    fderiv ℝ (fun y => a • w y) x = a • fderiv ℝ w x :=
  (h.hasFDerivAt.const_smul a).fderiv

theorem scaleDiv {w : X → X} {x : X} (a : ℝ) (h : DifferentiableAt ℝ w x) :
    divR (fun y => a • w y) x = a * divR w x := by
  unfold divR
  rw [scaleFDeriv a h]
  change LinearMap.trace ℝ X (a • (fderiv ℝ w x).toLinearMap) = _
  rw [map_smul]
  rfl

theorem scaleGrad {q : X → ℝ} {x : X} (a : ℝ) (h : DifferentiableAt ℝ q x) :
    gradient (fun y => a • q y) x = a • gradient q x := by
  simp [gradient, scaleFDeriv a h]

theorem init_scaled {u : X → X} (hu : AdmissibleInit u) (a : ℝ) :
    AdmissibleInit (fun x => a • u x) := by
  let B : X →L[ℝ] X := a • ContinuousLinearMap.id ℝ X
  constructor
  · exact contDiff_const.smul hu.smooth
  · intro x
    rw [scaleDiv a (hu.smooth.differentiable (by decide) x), hu.div_free x, mul_zero]
  · intro m K
    obtain ⟨C, hC⟩ := hu.decay m K
    refine ⟨‖B‖ * C, fun x => ?_⟩
    change ‖iteratedFDeriv ℝ m (B ∘ u) x‖ ≤ _
    rw [B.iteratedFDeriv_comp_left hu.smooth.contDiffAt (finite_le_infty m)]
    calc
      _ ≤ ‖B‖ * ‖iteratedFDeriv ℝ m u x‖ := by
        first | exact B.norm_compContinuousMultilinearMap_le _ | exact?
      _ ≤ ‖B‖ * (C / (1 + ‖x‖) ^ K) :=
        mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
      _ = _ := by ring

theorem scaleTime {w : X → ℝ → X} (hw : ContDiffOn ℝ ∞ (↿w) H)
    (x : X) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    derivWithin (fun s => a • w x (a * s)) (Ici 0) t =
      (a^2) • derivWithin (w x) (Ici 0) (a*t) := by
  have hm : MapsTo (fun s : ℝ => a*s) (Ici 0) (Ici 0) :=
    fun s hs => mul_nonneg ha hs
  have hi : HasDerivWithinAt (fun s : ℝ => a*s) a (Ici 0) t := by
    simpa using ((hasDerivAt_id t).const_mul a).hasDerivWithinAt (s := Ici 0)
  have hd := ((timeSlice hw x).differentiableOn (by decide) (a*t)
    (mul_nonneg ha ht)).hasDerivWithinAt
  have hc := hd.hasFDerivWithinAt.comp_hasDerivWithinAt t hi hm
  change HasDerivWithinAt (fun s => w x (a*s))
    (a • derivWithin (w x) (Ici 0) (a*t)) (Ici 0) t at hc
  simpa only [smul_smul, pow_two] using
    (hc.const_smul a).derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht)

set_option pp.notation false in
#check fun (w : X → X) (x : X) => Δ w x
#find Δ _ = _ • Δ _
#find Δ _ _ = _ • Δ _ _
#find Δ _ _ = ∑ i, _

def ForceScale (a : ℝ) (f : X → ℝ → X) (x : X) (s : ℝ) : X :=
  (a^2)⁻¹ • f x (a⁻¹*s)

set_option maxHeartbeats 600000 in
theorem transport
    (hLap : ∀ (w : X → X) (a : ℝ), ContDiff ℝ ∞ w → ∀ x,
      Δ (fun y => a • w y) x = a • Δ w x)
    {a : ℝ} (ha : 0 < a) {u : X → X} {f w : X → ℝ → X} {q : X → ℝ → ℝ}
    (hw : NSGlobalSol 1 (fun x => a⁻¹ • u x) (ForceScale a f) w q) :
    NSGlobalSol a u f (fun x t => a • w x (a*t)) (fun x t => (a^2) • q x (a*t)) := by
  constructor
  · intro x t ht
    have hs := mul_nonneg ha.le ht
    have hv := spaceSlice hw.velocity_smooth hs
    have hp := spaceSlice hw.pressure_smooth hs
    rw [scaleTime hw.velocity_smooth x ha.le ht,
      scaleFDeriv a (hv.differentiable (by decide) x),
      hLap _ a hv x, scaleGrad (a^2) (hp.differentiable (by decide) x)]
    have he := congrArg (fun z : X => (a^2) • z) (hw.equation x (a*t) hs)
    simp only [smul_add, smul_sub, one_smul, ForceScale, smul_smul] at he
    simpa [ContinuousLinearMap.smul_apply, map_smul, smul_smul, ← mul_assoc, ha.ne',
      pow_two] using he
  · intro x t ht
    rw [scaleDiv a ((spaceSlice hw.velocity_smooth (mul_nonneg ha.le ht)).differentiable
      (by decide) x), hw.div_free x (a*t) (mul_nonneg ha.le ht), mul_zero]
  · intro x
    simp [hw.initial_condition, smul_smul, ha.ne']
  · exact smoothScaled hw.velocity_smooth ha.le a
  · exact smoothScaled hw.pressure_smooth ha.le (a^2)
  · intro t ht
    have h := hw.square_integrable (a*t) (mul_nonneg ha.le ht)
    first
    | simpa [norm_smul] using h.const_mul ‖a‖
    | simpa [norm_smul, Pi.smul_apply, smul_eq_mul] using h.const_smul ‖a‖
  · obtain ⟨E, hE⟩ := hw.bounded_energy
    refine ⟨‖a‖ ^ 2 * E, fun t ht => ?_⟩
    simp only [norm_smul, mul_pow, integral_const_mul]
    exact mul_lt_mul_of_pos_left (hE (a*t) (mul_nonneg ha.le ht))
      (pow_pos (norm_pos_iff.mpr ha.ne') 2)

end Viscosity



end Problem
