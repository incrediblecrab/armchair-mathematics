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

open scoped ENNReal NNReal

private theorem interpolation_236 {F : Type*} [NormedAddCommGroup F] {u : V → F}
    (hu : AEStronglyMeasurable u volume) :
    eLpNorm u 3 volume ≤
      eLpNorm u 2 volume ^ (1 / 2 : ℝ) * eLpNorm u 6 volume ^ (1 / 2 : ℝ) := by
  let w := fun x : V => Real.sqrt ‖u x‖
  have hw : AEStronglyMeasurable w volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hu.norm
  let _ : (4 : ℝ≥0∞).HolderTriple 12 3 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  have H := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
    (p := 4) (q := 12) (r := 3) (fun a b : ℝ => a * b) 1
    (continuous_fst.mul continuous_snd) hw hw
    (Filter.Eventually.of_forall fun x => by simp [norm_mul])
  have heq : (fun x => w x * w x) = (fun x => ‖u x‖) :=
    funext fun x => Real.mul_self_sqrt (norm_nonneg _)
  have he (p : ℝ≥0∞) : eLpNorm w p volume =
      eLpNorm u (p * ENNReal.ofReal (1 / 2 : ℝ)) volume ^ (1 / 2 : ℝ) := by
    simpa only [w, Real.sqrt_eq_rpow] using
      eLpNorm_norm_rpow (p := p) u hu (by norm_num : (0 : ℝ) < 1 / 2)
  have h4 : (4 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) = 2 := by
    have H : ENNReal.ofReal (4 * (1 / 2 : ℝ)) = ENNReal.ofReal 4 * ENNReal.ofReal (1 / 2 : ℝ) :=
      ENNReal.ofReal_mul (by norm_num)
    norm_num at H ⊢
    exact H.symm
  have h12 : (12 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) = 6 := by
    have H : ENNReal.ofReal (12 * (1 / 2 : ℝ)) = ENNReal.ofReal 12 * ENNReal.ofReal (1 / 2 : ℝ) :=
      ENNReal.ofReal_mul (by norm_num)
    norm_num at H ⊢
    exact H.symm
  change eLpNorm (fun x => w x * w x) 3 volume ≤ _ at H
  simpa only [heq, eLpNorm_norm u hu, ENNReal.coe_one, one_mul, he, h4, h12] using H

private theorem convection_holder {u : V → V} (hu : AEStronglyMeasurable u volume)
    (hDu : AEStronglyMeasurable (fderiv ℝ u) volume) :
    eLpNorm (fun x => fderiv ℝ u x (u x)) 2 volume ≤
      eLpNorm (fderiv ℝ u) 6 volume * eLpNorm u 3 volume := by
  let _ : (6 : ℝ≥0∞).HolderTriple 3 2 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  have H := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 6) (q := 3) (r := 2)
    (fun (A : V →L[ℝ] V) (x : V) => A x) 1
    (continuous_fst.clm_apply continuous_snd) hDu hu
    (Filter.Eventually.of_forall fun x => by simpa using (fderiv ℝ u x).le_opNorm (u x))
  simpa using H

private theorem sobolev_26_compact {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {u : V → F} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    eLpNorm u 6 volume ≤
      (SNormLESNormFDerivOfEqConst F (volume : Measure V) 2 : ℝ≥0∞) *
        eLpNorm (fderiv ℝ u) 2 volume := by
  have H := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure V) hu hc
    (p := (2 : ℝ≥0)) (p' := (6 : ℝ≥0)) (by norm_num)
    (by norm_num [V]) (by norm_num [V])
  simpa using H

private theorem convection_compact :
    ∃ A B : ℝ≥0, ∀ (u : V → V), ContDiff ℝ ∞ u → HasCompactSupport u →
      eLpNorm (fun x => fderiv ℝ u x (u x)) 2 volume ≤
        (B * eLpNorm (fderiv ℝ (fderiv ℝ u)) 2 volume) *
          (eLpNorm u 2 volume ^ (1 / 2 : ℝ) *
            (A * eLpNorm (fderiv ℝ u) 2 volume) ^ (1 / 2 : ℝ)) := by
  refine ⟨SNormLESNormFDerivOfEqConst V (volume : Measure V) 2,
    SNormLESNormFDerivOfEqConst (V →L[ℝ] V) (volume : Measure V) 2, ?_⟩
  intro u hu hc
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  have h1 := sobolev_26_compact (hu.of_le (by simp)) hc
  have h2 := sobolev_26_compact (hd.of_le (by simp)) (hc.fderiv ℝ)
  have h3 := interpolation_236 hu.continuous.aestronglyMeasurable
  apply (convection_holder hu.continuous.aestronglyMeasurable
    hd.continuous.aestronglyMeasurable).trans
  exact mul_le_mul' h2 (h3.trans
    (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h1 (by norm_num))))



end Problem
