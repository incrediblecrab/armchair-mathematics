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

private theorem reflected_force_meas (f : V → ℝ → V) (hf : AdmissibleForce f) :
    StronglyMeasurable (fun t : ℝ => ∫ x, ‖f x |t|‖ ^ 2) := by
  have hg : Continuous (fun z : V × ℝ => (z.1, |z.2|)) :=
    continuous_fst.prodMk continuous_snd.abs
  have hs : ∀ z : V × ℝ, (z.1, |z.2|) ∈ (univ : Set V) ×ˢ Ici (0 : ℝ) :=
    fun z => ⟨mem_univ _, abs_nonneg z.2⟩
  have hc : Continuous (fun z : V × ℝ => f z.1 |z.2|) :=
    hf.smooth.continuousOn.comp_continuous hg hs
  exact (hc.norm.pow 2).stronglyMeasurable.integral_prod_left

private theorem force_tail_of_envelope (f : V → ℝ → V) (hf : AdmissibleForce f)
    {L T : ℝ} (hL : 0 ≤ L) (hT : 0 < T)
    (henv : ∀ t : ℝ, 0 ≤ t → (∫ x, ‖f x t‖ ^ 2) ≤ L / (1 + t) ^ 4) :
    IntegrableOn (fun t => ∫ x, ‖f x t‖ ^ 2) (Ioi T) ∧
    (∫ t in Ioi T, ∫ x, ‖f x t‖ ^ 2) ≤ L / (3 * T ^ 3) := by
  let q := fun t : ℝ => ∫ x, ‖f x t‖ ^ 2
  have hn (t : ℝ) : 0 ≤ q t := integral_nonneg fun x => sq_nonneg _
  have hmem := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := T))
  have heq : (fun t : ℝ => ∫ x, ‖f x |t|‖ ^ 2) =ᵐ[volume.restrict (Ioi T)] q := by
    filter_upwards [hmem] with t ht
    dsimp [q]
    rw [abs_of_nonneg (hT.trans ht).le]
  have hmeas : AEStronglyMeasurable q (volume.restrict (Ioi T)) :=
    (reflected_force_meas f hf).aestronglyMeasurable.congr heq
  have hi : IntegrableOn (fun t : ℝ => t ^ (-4 : ℝ)) (Ioi T) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hT
  have hmaj : IntegrableOn (fun t : ℝ => L * t ^ (-4 : ℝ)) (Ioi T) :=
    Integrable.const_mul hi L
  have hle : q ≤ᵐ[volume.restrict (Ioi T)] (fun t : ℝ => L * t ^ (-4 : ℝ)) := by
    filter_upwards [hmem] with t ht
    have ht' : 0 < t := hT.trans ht
    have hp : t ^ (4 : ℕ) ≤ (1 + t) ^ (4 : ℕ) :=
      pow_le_pow_left₀ ht'.le (by linarith) 4
    have hr : t ^ (-4 : ℝ) = (t ^ (4 : ℕ))⁻¹ := by
      rw [Real.rpow_neg ht'.le]
      norm_num
    calc
      q t ≤ L / (1 + t) ^ 4 := henv t ht'.le
      _ ≤ L / t ^ 4 := div_le_div_of_nonneg_left hL (pow_pos ht' 4) hp
      _ = _ := by rw [hr, div_eq_mul_inv]
  have hiq : IntegrableOn q (Ioi T) := hmaj.mono' hmeas (by
    filter_upwards [hle] with t ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hn t)] using ht)
  refine ⟨hiq, (integral_mono_ae hiq hmaj hle).trans_eq ?_⟩
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hT,
    show (-4 : ℝ) + 1 = -3 by norm_num, Real.rpow_neg hT.le]
  norm_num <;> field_simp [hT.ne']

private theorem inverse_square_budget {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..t, B / (1 + r) ^ 2) ≤ B := by
  have hd (r : ℝ) (hr : 0 ≤ r) :
      HasDerivAt (fun z : ℝ => -(B / (1 + z))) (B / (1 + r) ^ 2) r := by
    have hden := (hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_id r)
    have h := ((hasDerivAt_const r B).div hden (by change 1 + r ≠ 0; linarith)).neg
    change HasDerivAt (fun z : ℝ => -(B / (1 + z)))
      (-((0 * (1 + r) - B * (0 + 1)) / (1 + r) ^ 2)) r at h
    simpa [neg_div] using h
  have hc : ContinuousOn (fun r : ℝ => B / (1 + r) ^ 2) (Icc 0 t) := by
    apply continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
    intro r hr
    exact pow_ne_zero _ (by change 1 + r ≠ 0; linarith [hr.1])
  have hi : IntervalIntegrable (fun r : ℝ => B / (1 + r) ^ 2) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le ht]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hd r (by rw [uIcc_of_le ht] at hr; exact hr.1)) hi]
  have hnon : 0 ≤ B / (1 + t) := by positivity
  simp only [add_zero, div_one]
  linarith

private theorem sqrt_force_budget {q : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hq : ∀ t ≥ 0, q t ≤ L / (1 + t) ^ 4)
    (hmeas : StronglyMeasurable (fun t : ℝ => q |t|)) :
    ∀ t ≥ 0, IntervalIntegrable (fun r => Real.sqrt (q r)) volume 0 t ∧
      (∫ r in (0 : ℝ)..t, Real.sqrt (q r)) ≤ Real.sqrt L := by
  intro t ht
  let g := fun r : ℝ => Real.sqrt L / (1 + r) ^ 2
  have hg (r : ℝ) (hr : 0 ≤ r) : Real.sqrt (q r) ≤ g r := by
    have h := Real.sqrt_le_sqrt (hq r hr)
    rw [Real.sqrt_div hL] at h
    have he : Real.sqrt ((1 + r) ^ 4) = (1 + r) ^ 2 := by
      rw [show (1 + r) ^ 4 = ((1 + r) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg _)]
    rwa [he] at h
  have hgc : ContinuousOn g (Icc 0 t) := by
    apply continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
    intro r hr
    exact pow_ne_zero _ (by change 1 + r ≠ 0; linarith [hr.1])
  have hgi : IntervalIntegrable g volume 0 t :=
    (show ContinuousOn g (uIcc 0 t) by rwa [uIcc_of_le ht]).intervalIntegrable
  have hm := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))
  have hs : AEStronglyMeasurable (fun r => Real.sqrt (q r)) (volume.restrict (Ioc 0 t)) := by
    apply (Real.continuous_sqrt.comp_stronglyMeasurable hmeas).aestronglyMeasurable.congr
    filter_upwards [hm] with r hr
    simp [abs_of_nonneg hr.1.le]
  have hi : IntervalIntegrable (fun r => Real.sqrt (q r)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hgi ⊢
    apply hgi.mono' hs
    filter_upwards [hm] with r hr
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hg r hr.1.le
  exact ⟨hi, (intervalIntegral.integral_mono_on ht hi hgi
    (fun r hr => hg r hr.1)).trans (inverse_square_budget (Real.sqrt_nonneg L) ht)⟩

private theorem admissible_force_budgets (f : V → ℝ → V) (hf : AdmissibleForce f) :
    let q := fun t : ℝ => ∫ x, ‖f x t‖ ^ 2
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ t ≥ 0, Integrable (fun x => ‖f x t‖ ^ 2) ∧
        IntervalIntegrable (fun r => Real.sqrt (q r)) volume 0 t ∧
        (∫ r in (0 : ℝ)..t, Real.sqrt (q r)) ≤ B) ∧
      (∀ T > 0, IntegrableOn q (Ioi T) ∧
        (∫ r in Ioi T, q r) ≤ B ^ 2 / (3 * T ^ 3)) := by
  obtain ⟨L, hL, henv⟩ := force_square_envelope f hf
  let q := fun t : ℝ => ∫ x, ‖f x t‖ ^ 2
  have hq (t : ℝ) (ht : 0 ≤ t) : q t ≤ L / (1 + t) ^ 4 := (henv t ht).2
  have hs := sqrt_force_budget hL hq (reflected_force_meas f hf)
  refine ⟨Real.sqrt L, Real.sqrt_nonneg _, fun t ht => ⟨(henv t ht).1, hs t ht⟩, ?_⟩
  intro T hT
  simpa only [Real.sq_sqrt hL] using force_tail_of_envelope f hf hL hT hq

private theorem scalar_energy_dissipation
    {a b y : ℝ → ℝ} {ν A B U : ℝ}
    (hν : 0 < ν) (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (ha : ContinuousOn a (Icc 0 U))
    (ha₀ : ∀ r ∈ Icc 0 U, 0 ≤ a r)
    (hb₀ : ∀ r ∈ Icc 0 U, 0 ≤ b r)
    (hy₀ : ∀ r ∈ Icc 0 U, 0 ≤ y r)
    (hbi : ∀ t ∈ Icc 0 U, IntervalIntegrable b volume 0 t)
    (habi : ∀ t ∈ Icc 0 U, IntervalIntegrable (fun r => a r * b r) volume 0 t)
    (hbudget : ∀ t ∈ Icc 0 U, (∫ r in (0 : ℝ)..t, b r) ≤ B)
    (hE : ∀ t ∈ Icc 0 U,
      a t ^ 2 + 2 * ν * (∫ r in (0 : ℝ)..t, y r) ≤
        A ^ 2 + 2 * (∫ r in (0 : ℝ)..t, a r * b r)) :
    ∀ t ∈ Icc 0 U, a t ≤ A + 2 * B ∧
      (∫ r in (0 : ℝ)..t, y r) ≤ (A ^ 2 + 2 * (A + 2 * B) * B) / (2 * ν) := by
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc 0 U).Nonempty from ⟨0, le_rfl, hU⟩) ha
  have sub {t r : ℝ} (ht : t ∈ Icc 0 U) (hr : r ∈ Icc 0 t) : r ∈ Icc 0 U :=
    ⟨hr.1, hr.2.trans ht.2⟩
  have work (t : ℝ) (ht : t ∈ Icc 0 U) :
      (∫ r in (0 : ℝ)..t, a r * b r) ≤ a s * B := by
    calc
      _ ≤ ∫ r in (0 : ℝ)..t, a s * b r :=
        intervalIntegral.integral_mono_on ht.1 (habi t ht) ((hbi t ht).const_mul _)
          (fun r hr => mul_le_mul_of_nonneg_right (hmax (sub ht hr)) (hb₀ r (sub ht hr)))
      _ = a s * (∫ r in (0 : ℝ)..t, b r) := by rw [intervalIntegral.integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbudget t ht) (ha₀ s hs)
  have hyint : 0 ≤ ∫ r in (0 : ℝ)..s, y r :=
    intervalIntegral.integral_nonneg hs.1 (fun r hr => hy₀ r (sub hs hr))
  have hsbound : a s ≤ A + 2 * B := by
    by_contra! h
    have hpos : 0 < a s := by linarith
    have hAs : A ≤ a s := by linarith
    nlinarith only [hE s hs, work s hs,
      mul_nonneg (show 0 ≤ 2 * ν by positivity) hyint,
      mul_pos (sub_pos.mpr h) hpos, mul_nonneg hA (sub_nonneg.mpr hAs)]
  intro t ht
  refine ⟨(hmax ht).trans hsbound, (le_div_iff₀ (by positivity : 0 < 2 * ν)).mpr ?_⟩
  have hw := (work t ht).trans (mul_le_mul_of_nonneg_right hsbound hB)
  nlinarith only [hE t ht, hw, sq_nonneg (a t)]



end Problem
