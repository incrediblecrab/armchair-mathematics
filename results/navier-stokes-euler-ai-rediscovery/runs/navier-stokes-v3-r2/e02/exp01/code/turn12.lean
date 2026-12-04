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


-- from e01/library/l01
private abbrev V := EuclideanSpace ℝ (Fin 3)

private theorem compact_decay (u : V → V) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (m : ℕ) (K : ℝ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u x‖ ≤ C / (1 + ‖x‖) ^ K := by
  let g := iteratedFDeriv ℝ m u
  have hg : Continuous g := hu.continuous_iteratedFDeriv (by simp)
  have hcg : HasCompactSupport g := hc.iteratedFDeriv m
  have hpow (x : V) : 0 < (1 + ‖x‖) ^ K :=
    Real.rpow_pos_of_pos (by positivity) _
  have hweight : Continuous (fun x : V => (1 + ‖x‖) ^ K) := by
    apply Continuous.rpow_const (by fun_prop)
    exact fun x => Or.inl (ne_of_gt (by positivity))
  obtain ⟨C, hC⟩ := hcg.bddAbove_image (hg.norm.mul hweight).continuousOn
  refine ⟨max 0 C, fun x => (le_div_iff₀ (hpow x)).mpr ?_⟩
  change ‖g x‖ * (1 + ‖x‖) ^ K ≤ max 0 C
  by_cases hx : x ∈ tsupport g
  · exact (hC ⟨x, hx, rfl⟩).trans (le_max_right ..)
  · simp [image_eq_zero_of_notMem_tsupport hx]

private noncomputable def curlAtom (F : V → ℝ) (a b : V) (x : V) : V :=
  (fderiv ℝ F x a) • b - (fderiv ℝ F x b) • a

private theorem curlAtom_init (F : V → ℝ) (a b : V)
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    AdmissibleInit (curlAtom F a b) ∧ HasCompactSupport (curlAtom F a b) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ F) := by
    first
    | exact hF.fderiv_right (by simp)
    | exact (contDiff_infty_iff_fderiv.mp hF).2
    | exact?
  have hp (q : V) : ContDiff ℝ ∞ (fun x => fderiv ℝ F x q) :=
    (ContinuousLinearMap.apply ℝ ℝ q).contDiff.comp hD
  have hU : ContDiff ℝ ∞ (curlAtom F a b) :=
    ((hp a).smul contDiff_const).sub ((hp b).smul contDiff_const)
  have hcU : HasCompactSupport (curlAtom F a b) := by
    apply IsCompact.of_isClosed_subset (hc.fderiv ℝ) (isClosed_tsupport _)
    apply closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    apply subset_closure
    intro hz
    exact hx (by simp [curlAtom, hz])
  refine ⟨⟨hU, ?_, compact_decay _ hU hcU⟩, hcU⟩
  intro x
  let D := fderiv ℝ (fderiv ℝ F) x
  let L (q : V) : V →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ q).comp D
  have hL (q : V) : HasFDerivAt (fun y => fderiv ℝ F y q) (L q) x :=
    (ContinuousLinearMap.apply ℝ ℝ q).hasFDerivAt.comp x
      (hD.differentiable (by simp) x).hasFDerivAt
  have h : HasFDerivAt (curlAtom F a b)
      ((L a).smulRight b - (L b).smulRight a) x :=
    ((hL a).smul_const b).sub ((hL b).smul_const a)
  unfold divR
  rw [h.fderiv]
  change (LinearMap.trace ℝ V)
    (((L a : V →ₗ[ℝ] ℝ).smulRight b) - ((L b : V →ₗ[ℝ] ℝ).smulRight a)) = 0
  rw [map_sub, LinearMap.trace_smulRight, LinearMap.trace_smulRight, sub_eq_zero]
  have hs : IsSymmSndFDerivAt ℝ F x :=
    hF.contDiffAt.isSymmSndFDerivAt (by
      simp [minSmoothness] <;>
        first | infer_instance | exact ⟨inferInstance, rfl⟩ | exact ⟨inferInstance⟩ | exact?)
  exact hs b a

private theorem add_init {u v : V → V}
    (hu : AdmissibleInit u ∧ HasCompactSupport u)
    (hv : AdmissibleInit v ∧ HasCompactSupport v) :
    AdmissibleInit (u + v) ∧ HasCompactSupport (u + v) := by
  have hs : ContDiff ℝ ∞ (u + v) := hu.1.smooth.add hv.1.smooth
  have hc : HasCompactSupport (u + v) := hu.2.add hv.2
  refine ⟨⟨hs, ?_, compact_decay _ hs hc⟩, hc⟩
  intro x
  have hdu := hu.1.smooth.differentiable (by simp) x
  have hdv := hv.1.smooth.differentiable (by simp) x
  unfold divR
  rw [fderiv_add hdu hdv]
  change (LinearMap.trace ℝ V)
    ((fderiv ℝ u x : V →ₗ[ℝ] V) + (fderiv ℝ v x : V →ₗ[ℝ] V)) = 0
  rw [map_add]
  change divR u x + divR v x = 0
  rw [hu.1.div_free x, hv.1.div_free x, add_zero]

private theorem cutoffCurl_init (χ F G H : V → ℝ) (a b c : V)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) :
    AdmissibleInit
      (curlAtom (χ * F) c b + curlAtom (χ * G) a c + curlAtom (χ * H) b a) := by
  have atom (q : V → ℝ) (hq : ContDiff ℝ ∞ q) (i j : V) :
      AdmissibleInit (curlAtom (χ * q) i j) ∧ HasCompactSupport (curlAtom (χ * q) i j) :=
    curlAtom_init _ _ _ (hχ.mul hq) (show HasCompactSupport (χ • q) from hc.smul_right)
  exact (add_init (add_init (atom F hF c b) (atom G hG a c)) (atom H hH b a)).1

private theorem scalar_finite_lifespan_profile :
    ∃ e y z : ℝ → ℝ,
      (∀ t ∈ Ico (0 : ℝ) 1,
        1 ≤ e t ∧ e t ≤ 5 ∧ 1 ≤ y t ∧ y t ^ 2 ≤ e t * z t ∧
        HasDerivAt y (y t ^ 3 / 2) t ∧
        deriv y t / 2 + z t ≤ 2 * (e t * y t) ^ (1 / 4 : ℝ) * z t) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, IntervalIntegrable y volume 0 t ∧
        e t + 2 * (∫ r in (0 : ℝ)..t, y r) = 5) ∧
      (∀ H : ℝ, 1 ≤ H → ∃ t ∈ Ico (0 : ℝ) 1, y t = H) := by
  let g := fun t : ℝ => Real.sqrt (1 - t)
  let e := fun t : ℝ => 1 + 4 * g t
  let y := fun t : ℝ => 1 / g t
  let z := fun t : ℝ => y t ^ 3
  have gp (t : ℝ) (ht : t < 1) : 0 < g t :=
    Real.sqrt_pos.2 (sub_pos.mpr ht)
  have gd (t : ℝ) (ht : t < 1) :
      HasDerivAt g ((1 / (2 * g t)) * (-1)) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    change HasDerivAt (fun r : ℝ => 1 - r) (0 - 1) t at h
    have hinner : HasDerivAt (fun r : ℝ => 1 - r) (-1) t := by
      simpa only [zero_sub] using h
    exact (Real.hasDerivAt_sqrt (sub_pos.mpr ht).ne').comp t hinner
  have yd (t : ℝ) (ht : t < 1) : HasDerivAt y (y t ^ 3 / 2) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).div (gd t ht) (gp t ht).ne'
    convert h using 1 <;> first | rfl | (dsimp only [y]; field_simp [(gp t ht).ne'] <;> ring)
  refine ⟨e, y, z, ?_, ?_, ?_⟩
  · intro t ht
    have hp := gp t ht.2
    have hg₁ : g t ≤ 1 := by
      have hh := Real.sq_sqrt (sub_nonneg.mpr ht.2.le)
      change g t ^ 2 = 1 - t at hh
      nlinarith [ht.1, sq_nonneg (g t - 1)]
    have he : 1 ≤ e t := by dsimp [e]; linarith
    have hy : 1 ≤ y t := (le_div_iff₀ hp).mpr (by linarith)
    have hz : 0 ≤ z t := pow_nonneg (by linarith : 0 ≤ y t) 3
    have hprod : 1 ≤ e t * y t := by
      simpa using mul_le_mul he hy (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ e t)
    have hroot : 1 ≤ (e t * y t) ^ (1 / 4 : ℝ) := by
      simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hprod
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
    refine ⟨he, by dsimp [e]; linarith, hy, ?_, yd t ht.2, ?_⟩
    · calc
        y t ^ 2 ≤ z t := by
          dsimp [z]
          nlinarith only [mul_nonneg (sq_nonneg (y t)) (sub_nonneg.mpr hy)]
        _ ≤ e t * z t := by simpa using mul_le_mul_of_nonneg_right he hz
    · rw [(yd t ht.2).deriv]
      change z t / 2 / 2 + z t ≤ _
      nlinarith only [mul_le_mul_of_nonneg_right hroot hz, hz]
  · intro t ht
    have hc : ContinuousOn y (Icc 0 t) :=
      continuousOn_const.div ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn)
        (fun r hr => (gp r (hr.2.trans_lt ht.2)).ne')
    have hi : IntervalIntegrable y volume 0 t :=
      (show ContinuousOn y (uIcc 0 t) by rwa [uIcc_of_le ht.1]).intervalIntegrable
    have hd (r : ℝ) (hr : r ∈ Ioo 0 t) :
        HasDerivAt (fun u => (-2 : ℝ) * g u) (y r) r := by
      have h := (gd r (hr.2.trans ht.2)).const_mul (-2)
      convert h using 1 <;> first | rfl | (dsimp only [y]; field_simp [(gp r (hr.2.trans ht.2)).ne'] <;> ring)
    have hg : Continuous g := Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (continuous_const.mul hg).continuousOn hd hi
    refine ⟨hi, ?_⟩
    rw [heq]
    change 1 + 4 * g t + 2 * (-2 * g t - (-2) * g 0) = 5
    rw [show g 0 = 1 by simp [g]]
    ring
  · intro H hH
    have hp : 0 < H := by linarith
    let u := 1 / H
    have hu : 0 < u := by dsimp [u]; positivity
    have hu₁ : u ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
    refine ⟨1 - u ^ 2, ⟨?_, by nlinarith [sq_pos_of_pos hu]⟩, ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu₁) (by linarith : 0 ≤ 1 + u)]
    · change 1 / Real.sqrt (1 - (1 - u ^ 2)) = H
      rw [show 1 - (1 - u ^ 2) = u ^ 2 by ring, Real.sqrt_sq hu.le]
      simp [u]



end Problem
