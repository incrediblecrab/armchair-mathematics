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

private theorem strain_cutoff_gradient {η g : V → ℝ} {x : V}
    (hη : DifferentiableAt ℝ η x) (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun y => η y * g y) x‖ ^ 2 ≤
      2 * (η x ^ 2 * ‖fderiv ℝ g x‖ ^ 2 + ‖fderiv ℝ η x‖ ^ 2 * g x ^ 2) := by
  let a := |η x| * ‖fderiv ℝ g x‖
  let b := |g x| * ‖fderiv ℝ η x‖
  have hn : ‖fderiv ℝ (fun y => η y * g y) x‖ ≤ a + b := by
    change ‖fderiv ℝ (η * g) x‖ ≤ a + b
    rw [(hη.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
    calc
      _ ≤ _ := norm_add_le _ _
      _ = a + b := by simp [a, b, norm_smul, Real.norm_eq_abs, add_comm]
  calc
    _ ≤ (a + b) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith only [sq_nonneg (a - b)]
    _ = _ := by simp only [a, b, mul_pow, sq_abs]; ring

private theorem strain_sobolev :
    ∃ C : NNReal, ∀ φ : V → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      eLpNorm φ 6 volume ≤ (C : ENNReal) * eLpNorm (fderiv ℝ φ) 2 volume := by
  have hdim : Module.finrank ℝ V = 3 := by simp [V]
  refine ⟨SNormLESNormFDerivOfEqConst ℝ (volume : Measure V) 2, ?_⟩
  intro φ hφ hc
  simpa using eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure V) hφ hc
    (p := (2 : NNReal)) (p' := (6 : NNReal)) (by norm_num)
    (by rw [hdim]; decide) (by rw [hdim]; norm_num)

private theorem strain_holder_exponents {a b d : NNReal}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (h : a⁻¹ + b⁻¹ = d⁻¹) :
    ENNReal.HolderTriple (a : ENNReal) (b : ENNReal) (d : ENNReal) := by
  constructor
  simpa only [ENNReal.coe_add, ENNReal.coe_inv ha, ENNReal.coe_inv hb,
    ENNReal.coe_inv hd] using congrArg (fun x : NNReal => (x : ENNReal)) h

-- Taking μ to be volume restricted to a ball uses only the potential on that ball.
private theorem strain_local_potential_bound :
    ∃ C : NNReal, ∀ (μ : Measure V), μ ≤ volume → ∀ q φ : V → ℝ,
      ContDiff ℝ 1 φ → HasCompactSupport φ →
      eLpNorm (q • (φ • φ)) 1 μ ≤
        (eLpNorm q ((3 / 2 : NNReal) : ENNReal) μ * (C : ENNReal) ^ 2) *
          eLpNorm (fderiv ℝ φ) 2 volume ^ 2 := by
  obtain ⟨C, hC⟩ := strain_sobolev
  refine ⟨C, ?_⟩
  intro μ hμ q φ hφ hc
  letI : ENNReal.HolderTriple 6 6 3 := by
    simpa using strain_holder_exponents (a := 6) (b := 6) (d := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  letI : ENNReal.HolderTriple ((3 / 2 : NNReal) : ENNReal) 3 1 := by
    simpa using strain_holder_exponents (a := 3 / 2) (b := 3) (d := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs := (eLpNorm_mono_measure (p := 6) φ hμ).trans (hC φ hφ hc)
  have hh := eLpNorm_smul_le_mul_eLpNorm_of_pos (μ := μ) (φ := φ) (f := φ)
    (p := 6) (q := 6) (r := 3) (by norm_num)
  calc
    _ ≤ eLpNorm q ((3 / 2 : NNReal) : ENNReal) μ * eLpNorm (φ • φ) 3 μ :=
      eLpNorm_smul_le_mul_eLpNorm_of_pos (by norm_num)
    _ ≤ eLpNorm q ((3 / 2 : NNReal) : ENNReal) μ *
          (eLpNorm φ 6 μ * eLpNorm φ 6 μ) := mul_le_mul_left' hh _
    _ ≤ eLpNorm q ((3 / 2 : NNReal) : ENNReal) μ *
          (((C : ENNReal) * eLpNorm (fderiv ℝ φ) 2 volume) *
            ((C : ENNReal) * eLpNorm (fderiv ℝ φ) 2 volume)) :=
      mul_le_mul_left' (mul_le_mul' hs hs) _
    _ = _ := by simp only [pow_two]; ac_rfl



end Problem
