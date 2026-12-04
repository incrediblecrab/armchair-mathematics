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

private theorem force_square_envelope
    (f : V → ℝ → V) (hf : AdmissibleForce f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, 0 ≤ t →
      Integrable (fun x => ‖f x t‖ ^ 2) ∧
      (∫ x, ‖f x t‖ ^ 2) ≤ L / (1 + t) ^ 4 := by
  obtain ⟨C, hC⟩ := hf.decay 0 4
  let W := fun x : V => 1 / (1 + ‖x‖) ^ 4
  have hW : Integrable W := by
    have H := integrable_one_add_norm (E := V) (μ := volume) (r := 4) (by norm_num [V])
    refine H.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp [W]
    rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖)]
    norm_num [one_div]
  refine ⟨C ^ 2 * ∫ x, W x, mul_nonneg (sq_nonneg _)
    (integral_nonneg fun x => by dsimp [W]; positivity), ?_⟩
  intro t ht
  have hbound (x : V) :
      ‖f x t‖ ^ 2 ≤ (C ^ 2 / (1 + t) ^ 4) * W x := by
    have hd := hC x t ht
    rw [norm_iteratedFDerivWithin_zero] at hd
    change ‖f x t‖ ≤ C / (1 + ‖x‖ + t) ^ (4 : ℝ) at hd
    have hpow (a : ℝ) : a ^ (4 : ℝ) = a ^ (4 : ℕ) := by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast a 4
    rw [hpow] at hd
    have hx : 0 < 1 + ‖x‖ := by positivity
    have ht' : 0 < 1 + t := by positivity
    have hxt : 0 < 1 + ‖x‖ + t := by positivity
    have h₁ := pow_le_pow_left₀ hx.le (by linarith : 1 + ‖x‖ ≤ 1 + ‖x‖ + t) 2
    have h₂ := pow_le_pow_left₀ ht'.le
      (by linarith [norm_nonneg x] : 1 + t ≤ 1 + ‖x‖ + t) 2
    have hsm : (1 + ‖x‖) ^ 2 * (1 + t) ^ 2 ≤ (1 + ‖x‖ + t) ^ 4 := by
      calc
        _ ≤ (1 + ‖x‖ + t) ^ 2 * (1 + ‖x‖ + t) ^ 2 :=
          mul_le_mul h₁ h₂ (sq_nonneg _) (sq_nonneg _)
        _ = _ := by ring
    have hc' : ‖f x t‖ * ((1 + ‖x‖) ^ 2 * (1 + t) ^ 2) ≤ C :=
      (mul_le_mul_of_nonneg_left hsm (norm_nonneg _)).trans
        ((le_div_iff₀ (pow_pos hxt 4)).mp hd)
    have hsq := pow_le_pow_left₀ (by positivity) hc' 2
    dsimp [W]
    field_simp [hx.ne', ht'.ne']
    nlinarith only [hsq]
  have hmaj := hW.const_mul (C ^ 2 / (1 + t) ^ 4)
  have hc : Continuous (fun x : V => f x t) :=
    hf.smooth.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      (fun x => ⟨mem_univ _, ht⟩)
  have hi : Integrable (fun x => ‖f x t‖ ^ 2) := by
    apply hmaj.mono' (hc.norm.pow 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hbound x
  refine ⟨hi, (integral_mono hi hmaj hbound).trans_eq ?_⟩
  rw [integral_const_mul]
  ring

private theorem invsq_tail {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi T) ∧
    (∫ t in Ioi T, t ^ (-2 : ℝ)) = 1 / T := by
  constructor
  · first
    | exact integrableOn_Ioi_rpow_of_lt (by norm_num) hT
    | exact?
  · rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT]
    norm_num [one_div]

private theorem reflected_force_meas (f : V → ℝ → V) (hf : AdmissibleForce f) :
    StronglyMeasurable (fun t : ℝ => ∫ x, ‖f x |t|‖ ^ 2) := by
  have hc : Continuous (fun z : V × ℝ => f z.1 |z.2|) :=
    hf.smooth.continuousOn.comp_continuous (continuous_fst.prodMk continuous_snd.abs)
      (fun z => ⟨mem_univ _, abs_nonneg _⟩)
  have hm := (hc.norm.pow 2).stronglyMeasurable
  first
  | exact hm.integral_prod_left
  | exact hm.integral_prod_right
  | exact hm.integral_prod_left'
  | exact hm.integral_prod_right'
  | exact?



end Problem
