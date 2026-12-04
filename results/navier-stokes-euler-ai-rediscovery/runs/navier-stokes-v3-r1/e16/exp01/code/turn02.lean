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

open scoped BigOperators

namespace MildCertificate

section Slab
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def increment (B : X →L[ℝ] X →L[ℝ] Y) (w x : X) : Y :=
  B (w + x) x + B x w

private theorem bilinear_cap (B : X →L[ℝ] X →L[ℝ] Y) {K U V : ℝ}
    (hB : ‖B‖ ≤ K) {a b : X} (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ V) :
    ‖B a b‖ ≤ K * U * V := by
  have hK := (norm_nonneg B).trans hB
  exact ((B a).le_opNorm b).trans
    (mul_le_mul ((B.le_opNorm a).trans (mul_le_mul hB ha (norm_nonneg a) hK))
      hb (norm_nonneg b) (mul_nonneg hK ((norm_nonneg a).trans ha)))

theorem increment_bound (B : X →L[ℝ] X →L[ℝ] Y) {K W R : ℝ}
    (hB : ‖B‖ ≤ K) {w x : X} (hw : ‖w‖ ≤ W) (hx : ‖x‖ ≤ R) :
    ‖increment B w x‖ ≤ K * (2 * W * R + R^2) := calc
  _ ≤ ‖B (w + x) x‖ + ‖B x w‖ := norm_add_le _ _
  _ ≤ K * (W + R) * R + K * R * W :=
    add_le_add (bilinear_cap B hB ((norm_add_le _ _).trans (add_le_add hw hx)) hx)
      (bilinear_cap B hB hx hw)
  _ = _ := by ring

theorem increment_lipschitz (B : X →L[ℝ] X →L[ℝ] Y) {K W R : ℝ}
    (hB : ‖B‖ ≤ K) {w x y : X} (hw : ‖w‖ ≤ W) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖increment B w x - increment B w y‖ ≤ 2 * K * (W + R) * ‖x - y‖ := by
  have he : increment B w x - increment B w y =
      B (w + x) (x - y) + B (x - y) (w + y) := by
    simp only [increment, map_add, map_sub, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply]
    abel
  rw [he]
  calc
    _ ≤ ‖B (w + x) (x - y)‖ + ‖B (x - y) (w + y)‖ := norm_add_le _ _
    _ ≤ K * (W + R) * ‖x - y‖ + K * ‖x - y‖ * (W + R) :=
      add_le_add (bilinear_cap B hB ((norm_add_le _ _).trans (add_le_add hw hx)) le_rfl)
        (bilinear_cap B hB le_rfl ((norm_add_le _ _).trans (add_le_add hw hy)))
    _ = _ := by ring
end Slab

theorem polydisc_fixed_point {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)] [∀ i, CompleteSpace (X i)]
    (R : ι → ℝ) (hr : ∀ i, 0 < R i) (T : (∀ i, X i) → (∀ i, X i))
    (hball : ∀ x, (∀ i, ‖x i‖ ≤ R i) → ∀ i, ‖T x i‖ ≤ R i)
    (hdiff : ∀ x y, (∀ i, ‖x i‖ ≤ R i) → (∀ i, ‖y i‖ ≤ R i) →
      ∀ l : ℝ, 0 ≤ l → (∀ i, ‖x i - y i‖ ≤ R i * l) →
        ∀ i, ‖T x i - T y i‖ ≤ R i * (3 / 4 * l)) :
    ∃ x, (∀ i, ‖x i‖ ≤ R i) ∧ T x = x := by
  let S (i : ι) := ↥(Metric.closedBall (0 : X i) 1)
  letI (i : ι) : CompleteSpace (S i) := Metric.isClosed_closedBall.completeSpace_coe
  letI : Nonempty (∀ i, S i) := ⟨fun i => ⟨0, by simp [Metric.mem_closedBall]⟩⟩
  let u (x : ∀ i, S i) (i : ι) : X i := R i • (x i : X i)
  have hu (x : ∀ i, S i) (i : ι) : ‖u x i‖ ≤ R i := by
    have h : ‖(x i : X i)‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using (x i).2
    simpa only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (hr i), mul_one] using
      mul_le_mul_of_nonneg_left h (hr i).le
  let F (x : ∀ i, S i) (i : ι) : S i :=
    ⟨(R i)⁻¹ • T (u x) i, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hr i))]
      calc
        _ ≤ (R i)⁻¹ * R i :=
          mul_le_mul_of_nonneg_left (hball _ (hu x) i) (inv_pos.mpr (hr i)).le
        _ = 1 := inv_mul_cancel₀ (hr i).ne'⟩
  let c : NNReal := ⟨3 / 4, by norm_num⟩
  have hf : ContractingWith c F := by
    refine ⟨by norm_num [c], LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (F x) (F y) ≤ (3 / 4 : ℝ) * dist x y
    apply (dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)).2
    intro i
    have hv (j : ι) : ‖u x j - u y j‖ ≤ R j * dist x y := by
      change ‖R j • (x j : X j) - R j • (y j : X j)‖ ≤ _
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (hr j)]
      apply mul_le_mul_of_nonneg_left _ (hr j).le
      rw [← dist_eq_norm]
      exact dist_le_pi_dist x y j
    change dist ((R i)⁻¹ • T (u x) i) ((R i)⁻¹ • T (u y) i) ≤ _
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hr i))]
    calc
      _ ≤ (R i)⁻¹ * (R i * (3 / 4 * dist x y)) :=
        mul_le_mul_of_nonneg_left (hdiff _ _ (hu x) (hu y) _ dist_nonneg hv i)
          (inv_pos.mpr (hr i)).le
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (hr i).ne', one_mul]
  let x := ContractingWith.fixedPoint F hf
  have hx : F x = x := hf.fixedPoint_isFixedPt
  refine ⟨u x, hu x, funext fun i => ?_⟩
  have h : (R i)⁻¹ • T (u x) i = (x i : X i) :=
    congrArg (fun z : ∀ j, S j => (z i : X i)) hx
  change T (u x) i = R i • (x i : X i)
  rw [← h, smul_smul, mul_inv_cancel₀ (hr i).ne', one_smul]

end MildCertificate



end Problem
