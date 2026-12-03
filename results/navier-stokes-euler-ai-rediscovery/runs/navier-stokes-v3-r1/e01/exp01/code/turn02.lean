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

noncomputable def timeMap (a : ℝ) : (X × ℝ) →L[ℝ] (X × ℝ) :=
  (ContinuousLinearMap.fst ℝ X ℝ).prod (a • ContinuousLinearMap.snd ℝ X ℝ)

@[simp] theorem timeMap_apply (a : ℝ) (z : X × ℝ) :
    timeMap a z = (z.1, a * z.2) := rfl

theorem maps_timeMap {a : ℝ} (ha : 0 ≤ a) : Set.MapsTo (timeMap a) H H := by
  intro z hz
  exact ⟨Set.mem_univ _, mul_nonneg ha hz.2⟩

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
  left_inv := by intro z; simp [← mul_assoc, ha.ne']
  right_inv := by intro z; simp [← mul_assoc, ha.ne']
  continuous_toFun := (timeMap a).continuous
  continuous_invFun := (timeMap a⁻¹).continuous

theorem preimage_timeEquiv {a : ℝ} (ha : 0 < a) : (timeEquiv ha) ⁻¹' H = H := by
  apply Set.ext
  intro z
  constructor
  · intro hz
    refine ⟨Set.mem_univ _, ?_⟩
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
    have hz : z ∈ H := ⟨Set.mem_univ _, hs⟩
    have hw : ContDiffWithinAt ℝ m W H z := (hW z hz).of_le (by simp)
    have hcomp : iteratedFDerivWithin ℝ m (B ∘ W) H z =
        B.compContinuousMultilinearMap (iteratedFDerivWithin ℝ m W H z) := by
      first
      | apply B.iteratedFDerivWithin_comp_left <;>
          first | assumption | exact uniqueH | exact hW z hz | simp
      | exact?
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

#check ContinuousLinearMap.iteratedFDerivWithin_comp_left
#check ContinuousLinearMap.iteratedFDeriv_comp_left
#check InnerProductSpace.laplacian
#check HasDerivWithinAt.comp
#check HasFDerivWithinAt.comp_hasDerivWithinAt

example (a : ℝ) (w : X → X) (hw : ContDiff ℝ ∞ w) (x : X) :
    Δ (fun y => a • w y) x = a • Δ w x := by
  first
  | solve | simp [hw]
  | solve | exact?
  | unfold InnerProductSpace.laplacian
    trace_state
    sorry

end Viscosity



end Problem
