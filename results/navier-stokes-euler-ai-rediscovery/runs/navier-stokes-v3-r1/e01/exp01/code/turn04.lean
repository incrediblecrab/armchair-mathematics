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

noncomputable def timeMap (a : ℝ) : (X × ℝ) →L[ℝ] (X × ℝ) :=
  (ContinuousLinearMap.fst ℝ X ℝ).prod (a • ContinuousLinearMap.snd ℝ X ℝ)

@[simp] theorem timeMap_apply (a : ℝ) (z : X × ℝ) :
    timeMap a z = (z.1, a * z.2) := rfl

theorem maps_timeMap {a : ℝ} (ha : 0 ≤ a) : MapsTo (timeMap a) H H := by
  intro z hz
  exact ⟨mem_univ _, mul_nonneg ha hz.2⟩

theorem uniqueH : UniqueDiffOn ℝ H :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici (0 : ℝ))

theorem timeMap_norm_le (a : ℝ) : ‖timeMap a‖ ≤ max 1 ‖a‖ := by
  have hM : (0 : ℝ) ≤ max 1 ‖a‖ := zero_le_one.trans (le_max_left _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro z
  change max ‖z.1‖ ‖a * z.2‖ ≤ max 1 ‖a‖ * max ‖z.1‖ ‖z.2‖
  rw [norm_mul]
  apply max_le
  · calc
      ‖z.1‖ = 1 * ‖z.1‖ := (one_mul _).symm
      _ ≤ _ := mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) hM
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) hM

noncomputable def timeEquiv {a : ℝ} (ha : 0 < a) : (X × ℝ) ≃L[ℝ] (X × ℝ) where
  toFun := timeMap a
  invFun := timeMap a⁻¹
  map_add' := (timeMap a).map_add
  map_smul' := (timeMap a).map_smul
  left_inv := by intro z; simp [ha.ne']
  right_inv := by intro z; simp [ha.ne']
  continuous_toFun := (timeMap a).continuous
  continuous_invFun := (timeMap a⁻¹).continuous

theorem preimage_timeEquiv {a : ℝ} (ha : 0 < a) : (timeEquiv ha) ⁻¹' H = H := by
  ext z
  constructor
  · intro hz
    refine ⟨mem_univ _, ?_⟩
    change 0 ≤ z.2
    have h : 0 ≤ a * z.2 := hz.2
    by_contra! hn
    exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg ha hn)
  · exact fun hz => maps_timeMap ha.le hz

theorem jet_timeMap (F : X × ℝ → X) {a : ℝ} (ha : 0 < a) {z : X × ℝ}
    (hz : z ∈ H) (m : ℕ) :
    iteratedFDerivWithin ℝ m (F ∘ timeMap a) H z =
      (iteratedFDerivWithin ℝ m F H (timeMap a z)).compContinuousLinearMap
        (fun _ => timeMap a) := by
  have h := (timeEquiv ha).iteratedFDerivWithin_comp_right F uniqueH
    (x := z) (maps_timeMap ha.le hz) m
  rw [preimage_timeEquiv] at h
  exact h

theorem reweight {ν r s K C : ℝ} (hν : 0 < ν) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hC : 0 ≤ C) :
    C / (1 + r + s / ν) ^ (max K 0) ≤
      (C * (max 1 ν) ^ (max K 0)) / (1 + r + s) ^ K := by
  have hA : 0 ≤ 1 + r + s / ν := by positivity
  have hM : 0 ≤ max 1 ν := zero_le_one.trans (le_max_left _ _)
  have hbase : 1 + r + s ≤ max 1 ν * (1 + r + s / ν) := by
    calc
      1 + r + s = 1 * (1 + r) + ν * (s / ν) := by field_simp [ne_of_gt hν]
      _ ≤ max 1 ν * (1 + r) + max 1 ν * (s / ν) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hs hν.le))
      _ = _ := by ring
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by positivity) _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  calc
    (1 + r + s) ^ K ≤ (1 + r + s) ^ (max K 0) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
    _ ≤ (max 1 ν * (1 + r + s / ν)) ^ (max K 0) :=
      Real.rpow_le_rpow (by positivity) hbase (le_max_right _ _)
    _ = _ := Real.mul_rpow hM hA

set_option maxHeartbeats 800000 in
theorem force_scaled {f : X → ℝ → X} (hf : AdmissibleForce f)
    {ν : ℝ} (hν : 0 < ν) (B : X →L[ℝ] X) :
    AdmissibleForce (fun x s => B (f x (ν⁻¹ * s))) := by
  let a := ν⁻¹
  have ha : 0 < a := inv_pos.mpr hν
  let F : X × ℝ → X := ↿f
  let W := F ∘ timeMap a
  have hW : ContDiffOn ℝ ∞ W H :=
    hf.smooth.comp (timeMap a).contDiff.contDiffOn (maps_timeMap ha.le)
  constructor
  · change ContDiffOn ℝ ∞ (B ∘ W) H
    exact B.contDiff.contDiffOn.comp hW (Set.mapsTo_univ _ _)
  · intro m K
    obtain ⟨C, hC⟩ := hf.decay m (max K 0)
    let D := max C 0
    let M := max 1 ‖a‖
    let Q := D * (max 1 ν) ^ (max K 0)
    refine ⟨(‖B‖ * M ^ m) * Q, ?_⟩
    intro x s hs
    let z : X × ℝ := (x, s)
    have hz : z ∈ H := ⟨mem_univ _, hs⟩
    have hcomp := B.iteratedFDerivWithin_comp_left (hW z hz) uniqueH hz (finite_le_infty m)
    have hB : ‖B.compContinuousMultilinearMap (iteratedFDerivWithin ℝ m W H z)‖ ≤
        ‖B‖ * ‖iteratedFDerivWithin ℝ m W H z‖ := by
      first | exact B.norm_compContinuousMultilinearMap_le _ | exact?
    have hj : ‖iteratedFDerivWithin ℝ m W H z‖ ≤
        ‖iteratedFDerivWithin ℝ m F H (timeMap a z)‖ * ‖timeMap a‖ ^ m := by
      dsimp only [W]
      rw [jet_timeMap F ha hz]
      simpa using (iteratedFDerivWithin ℝ m F H (timeMap a z)).norm_compContinuousLinearMap_le
        (fun _ : Fin m => timeMap a)
    have hF : ‖iteratedFDerivWithin ℝ m F H (timeMap a z)‖ ≤ Q / (1 + ‖x‖ + s) ^ K := by
      apply (hC x (a * s) (mul_nonneg ha.le hs)).trans
      calc
        C / (1 + ‖x‖ + a * s) ^ (max K 0) ≤ D / (1 + ‖x‖ + a * s) ^ (max K 0) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
        _ ≤ _ := by
          simpa only [Q, a, div_eq_mul_inv, mul_comm s ν⁻¹] using
            (reweight (K := K) hν (norm_nonneg x) hs (le_max_right C 0))
    have hpow : ‖timeMap a‖ ^ m ≤ M ^ m :=
      pow_le_pow_left₀ (norm_nonneg _) (timeMap_norm_le a) _
    change ‖iteratedFDerivWithin ℝ m (B ∘ W) H z‖ ≤ _
    rw [hcomp]
    calc
      _ ≤ ‖B‖ * ‖iteratedFDerivWithin ℝ m W H z‖ := hB
      _ ≤ ‖B‖ * (‖iteratedFDerivWithin ℝ m F H (timeMap a z)‖ * ‖timeMap a‖ ^ m) :=
        mul_le_mul_of_nonneg_left hj (norm_nonneg _)
      _ ≤ ‖B‖ * ((Q / (1 + ‖x‖ + s) ^ K) * M ^ m) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hF hpow (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans hF))
          (norm_nonneg _)
      _ = _ := by ring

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
  unfold gradient
  rw [scaleFDeriv a h] <;> simp

theorem init_scaled {u : X → X} (hu : AdmissibleInit u) (a : ℝ) :
    AdmissibleInit (fun x => a • u x) := by
  let B : X →L[ℝ] X := a • ContinuousLinearMap.id ℝ X
  constructor
  · change ContDiff ℝ ∞ (B ∘ u)
    exact B.contDiff.comp hu.smooth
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
  have he := (hc.const_smul a).derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht)
  have hfun : a • (fun s : ℝ => w x (a*s)) = (fun s : ℝ => a • w x (a*s)) := by
    funext s
    rfl
  simpa only [hfun, smul_smul, pow_two] using he

noncomputable def ForceScale (a : ℝ) (f : X → ℝ → X) (x : X) (s : ℝ) : X :=
  (a^2)⁻¹ • f x (a⁻¹*s)

def LapScale : Prop := ∀ (w : X → X) (a : ℝ), ContDiff ℝ ∞ w → ∀ x,
  Δ (fun y => a • w y) x = a • Δ w x

set_option maxHeartbeats 600000 in
theorem transport (hLap : LapScale)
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
    simpa [norm_smul] using h.const_mul ‖a‖
  · obtain ⟨E, hE⟩ := hw.bounded_energy
    refine ⟨‖a‖ ^ 2 * E, fun t ht => ?_⟩
    simp only [norm_smul, mul_pow, integral_const_mul]
    exact mul_lt_mul_of_pos_left (hE (a*t) (mul_nonneg ha.le ht))
      (pow_pos (norm_pos_iff.mpr ha.ne') 2)

def UnitP : Prop := ∀ (u : X → X) (f : X → ℝ → X),
  AdmissibleInit u → AdmissibleForce f → ∃ v p, NSGlobalSol 1 u f v p

theorem iff_unit_of_lap (hLap : LapScale) : P ↔ UnitP := by
  constructor
  · exact fun h => h 1 one_pos
  · intro h a ha u f hu hf
    have hg : AdmissibleForce (ForceScale a f) :=
      force_scaled hf ha ((a^2)⁻¹ • ContinuousLinearMap.id ℝ X)
    obtain ⟨w, q, hw⟩ :=
      h _ _ (init_scaled hu a⁻¹) hg
    exact ⟨_, _, transport hLap ha (u := u) (f := f) hw⟩

set_option maxHeartbeats 1600000 in
theorem scaleLap : LapScale := by
  intro w a hw x
  have h₂ : ContDiff ℝ 2 w := hw.of_le (by decide)
  have hx := h₂.contDiffAt (x := x)
  let B : X →L[ℝ] X := a • ContinuousLinearMap.id ℝ X
  have hj : iteratedFDeriv ℝ 2 (fun y => a • w y) x = a • iteratedFDeriv ℝ 2 w x := by
    change iteratedFDeriv ℝ 2 (B ∘ w) x = _
    rw [B.iteratedFDeriv_comp_left hw.contDiffAt (finite_le_infty 2)]
    ext e <;> rfl
  first
  | solve | simp [hw, h₂, hx]
  | solve | exact?
  | change Δ (a • w) x = a • Δ w x
    exact?
  | exact congrFun (show Δ (a • w) = a • Δ w by exact?) x
  | change Δ (B ∘ w) x = B (Δ w x)
    exact?
  | exact congrFun (show Δ (B ∘ w) = B ∘ (Δ w) by exact?) x
  | unfold Laplacian.laplacian
    try dsimp only
    first
    | solve | simp [hj, Finset.smul_sum]
    | trace_state
      fail "unfolded Laplacian goal"

theorem iff_unit : P ↔ UnitP := iff_unit_of_lap scaleLap

#find (Δ (_ : X → X)) (_ : X) = _

end Viscosity



end Problem
