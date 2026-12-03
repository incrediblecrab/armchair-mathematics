import Mathlib

namespace Problem

open ContDiff Set MeasureTheory

noncomputable
def divR (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (fderiv ℝ v x).trace ℝ (EuclideanSpace ℝ (Fin 3))

structure AdmissibleInit (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  cinf : ContDiff ℝ ∞ u₀
  solenoidal : ∀ x, divR u₀ x = 0
  rapid_decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖) ^ K

structure EulerGlobalSol
    (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop where
  equation : ∀ x, ∀ t ≥ 0,
    derivWithin (v x ·) (Set.Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      -gradient (p · t) x
  incompressible : ∀ x, ∀ t ≥ 0, divR (v · t) x = 0
  init : ∀ x, v x 0 = u₀ x
  v_smooth : ContDiffOn ℝ ∞ (↿v) (Set.univ ×ˢ Set.Ici 0)
  p_smooth : ContDiffOn ℝ ∞ (↿p) (Set.univ ×ˢ Set.Ici 0)
  square_integrable : ∀ t ≥ 0, MemLp (‖v · t‖) 2
  bounded_energy : ∃ E : ℝ, ∀ t ≥ 0, (∫ x : EuclideanSpace ℝ (Fin 3), ‖v x t‖ ^ 2) < E

def P : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
    AdmissibleInit u₀ → ∃ v p, EulerGlobalSol u₀ v p

-- library carried over from euler-v3-r1

-- from e01/library/l00
theorem AdmissibleInit.deriv_memLp_two
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) (m : ℕ) :
    MemLp (iteratedFDeriv ℝ m u₀) 2 := by
  have hm : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hf := ContDiff.continuous_iteratedFDeriv hm h.cinf
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
  obtain ⟨C, hC⟩ := h.rapid_decay m 2
  have hw : Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
      (1 + ‖x‖) ^ (-(4 : ℝ))) :=
    integrable_one_add_norm (by norm_num [finrank_euclideanSpace])
  apply (hw.const_mul (C ^ 2)).mono' (hf.norm.pow 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  have h₂ : (1 + ‖x‖) ^ (2 : ℝ) = (1 + ‖x‖) ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (1 + ‖x‖) 2
  have h₄ : (1 + ‖x‖) ^ (4 : ℝ) = (1 + ‖x‖) ^ (4 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (1 + ‖x‖) 4
  have hb := hC x
  rw [h₂] at hb
  change ‖‖iteratedFDeriv ℝ m u₀ x‖ ^ 2‖ ≤ C ^ 2 * (1 + ‖x‖) ^ (-(4 : ℝ))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.rpow_neg (by positivity), h₄]
  calc
    ‖iteratedFDeriv ℝ m u₀ x‖ ^ 2 ≤ (C / (1 + ‖x‖) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = _ := by rw [div_pow, ← pow_mul, div_eq_mul_inv]

-- from e01/library/l01
theorem AdmissibleInit.deriv_norm_memLp_two
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) (m : ℕ) :
    MemLp (fun x => ‖iteratedFDeriv ℝ m u₀ x‖) 2 :=
  (h.deriv_memLp_two m).norm

-- from e01/library/l02
theorem AdmissibleInit.velocity_norm_memLp_two
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) : MemLp (fun x => ‖u₀ x‖) 2 := by
  simpa only [norm_iteratedFDeriv_zero] using h.deriv_norm_memLp_two 0

-- from e01/library/l03
theorem AdmissibleInit.energy_integrable
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) : Integrable (fun x => ‖u₀ x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq h.cinf.continuous.norm.aestronglyMeasurable).1
    h.velocity_norm_memLp_two

open scoped ENNReal

/-- On a finite time slab, `v ∈ L³` and `p ∈ L^(3/2)` suffice to make the
time-integrated energy flux integrable in space. Pairing it with a cutoff
gradient gives exactly the time integral of the spatial flux pairing. -/
theorem timeIntegrated_energyFlux
    {v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {T : ℝ}
    (hv : MemLp (↿v) 3 (volume.prod (volume.restrict (Ioc 0 T))))
    (hp : MemLp (↿p) (3 / 2) (volume.prod (volume.restrict (Ioc 0 T)))) :
    let J := fun (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) =>
      (‖v x t‖ ^ 2 + 2 * p x t) • v x t
    Integrable (fun x => ∫ t in Ioc 0 T, J x t) ∧
      ∀ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiff ℝ 1 φ → HasCompactSupport φ →
        (∫ x, (fderiv ℝ φ x) (∫ t in Ioc 0 T, J x t)) =
          ∫ t in Ioc 0 T, ∫ x, (fderiv ℝ φ x) (J x t) := by
  let X := EuclideanSpace ℝ (Fin 3)
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let V : X × ℝ → X := ↿v
  let Q : X × ℝ → ℝ := ↿p
  let F : X × ℝ → X := fun z => (‖V z‖ ^ 2 + 2 * Q z) • V z
  change MemLp V 3 (volume.prod μ) at hv
  change MemLp Q (3 / 2) (volume.prod μ) at hp
  have h3 : Integrable (fun z => ‖V z‖ ^ (3 : ℕ)) (volume.prod μ) := by
    have h : Integrable (fun z => ‖V z‖ ^ (3 : ℝ≥0∞).toReal) (volume.prod μ) := by
      first
      | exact hv.integrable_norm_rpow (by norm_num) (by norm_num)
      | exact hv.integrable_norm_rpow (by norm_num)
    convert h using 1 <;> norm_num
  have h32 : Integrable (fun z => ‖Q z‖ ^ ((3 : ℝ) / 2)) (volume.prod μ) := by
    have h : Integrable (fun z => ‖Q z‖ ^ (3 / 2 : ℝ≥0∞).toReal) (volume.prod μ) := by
      first
      | exact hp.integrable_norm_rpow (by norm_num) (by norm_num)
      | exact hp.integrable_norm_rpow (by norm_num)
    convert h using 1 <;> norm_num [ENNReal.toReal_div]
  have bound (a q : ℝ) (ha : 0 ≤ a) :
      ‖a ^ 2 + 2 * q‖ * a ≤ 3 * a ^ 3 + 2 * ‖q‖ ^ ((3 : ℝ) / 2) := by
    let c := Real.sqrt ‖q‖
    have hc : 0 ≤ c := Real.sqrt_nonneg _
    have hc2 : c ^ 2 = ‖q‖ := Real.sq_sqrt (norm_nonneg _)
    have hc3 : ‖q‖ ^ ((3 : ℝ) / 2) = c ^ 3 := by
      calc
        _ = ‖q‖ ^ ((1 / 2 : ℝ) * 3) := by norm_num
        _ = (‖q‖ ^ (1 / 2 : ℝ)) ^ (3 : ℝ) := Real.rpow_mul (norm_nonneg _) _ _
        _ = c ^ 3 := by rw [← Real.sqrt_eq_rpow]; norm_num [c]
    have hn : ‖a ^ 2 + 2 * q‖ ≤ a ^ 2 + 2 * ‖q‖ := by
      calc
        _ ≤ ‖a ^ 2‖ + ‖2 * q‖ := norm_add_le _ _
        _ = _ := by rw [norm_mul, Real.norm_of_nonneg (sq_nonneg a)]; norm_num
    calc
      _ ≤ (a ^ 2 + 2 * ‖q‖) * a := mul_le_mul_of_nonneg_right hn ha
      _ ≤ _ := by
        rw [hc3, ← hc2]
        nlinarith [mul_nonneg (sq_nonneg (a - c)) (show 0 ≤ a + 2 * c by positivity),
          pow_nonneg ha 3, pow_nonneg hc 3]
  have hF : Integrable F (volume.prod μ) := by
    apply ((h3.const_mul 3).add (h32.const_mul 2)).mono'
    · have hV := hv.aestronglyMeasurable
      have hQ := hp.aestronglyMeasurable
      change AEStronglyMeasurable (fun z => (‖V z‖ ^ 2 + 2 * Q z) • V z) _
      first
      | exact ((hV.norm.pow 2).add (aestronglyMeasurable_const.mul hQ)).smul hV
      | fun_prop (disch := assumption)
    · apply Filter.Eventually.of_forall
      intro z
      simpa only [F, norm_smul, Pi.add_apply] using bound ‖V z‖ (Q z) (norm_nonneg _)
  constructor
  · first | exact hF.integral_prod_left | exact hF.integral_prod_right
  · intro φ hφ hcφ
    have hD : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by decide)
    obtain ⟨C, hC⟩ := (hcφ.fderiv ℝ).exists_bound_of_continuous hD
    let G : X × ℝ → ℝ := fun z => (fderiv ℝ φ z.1) (F z)
    have hG : Integrable G (volume.prod μ) := by
      apply (hF.norm.const_mul C).mono'
      · have hA : AEStronglyMeasurable (fun z : X × ℝ => fderiv ℝ φ z.1)
              (volume.prod μ) := (hD.comp continuous_fst).aestronglyMeasurable
        have hFm := hF.aestronglyMeasurable
        dsimp only [G]
        first
        | exact hA.clm_apply hFm
        | have he : Continuous (fun y : (X →L[ℝ] ℝ) × X => y.1 y.2) := by fun_prop
          exact he.comp_aestronglyMeasurable (hA.prodMk hFm)
        | fun_prop (disch := assumption)
      · apply Filter.Eventually.of_forall
        intro z
        exact ((fderiv ℝ φ z.1).le_opNorm (F z)).trans
          (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
    have hsec : ∀ᵐ x : X, Integrable (fun t => F (x, t)) μ := by
      first | exact hF.prod_right_ae | exact hF.prod_left_ae
    change (∫ x : X, (fderiv ℝ φ x) (∫ t, F (x, t) ∂μ)) =
      ∫ t, (∫ x : X, G (x, t)) ∂μ
    calc
      _ = ∫ x : X, ∫ t, G (x, t) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hsec] with x hx
        first
        | exact (fderiv ℝ φ x).integral_comp_comm hx
        | exact ((fderiv ℝ φ x).integral_comp_comm hx).symm
      _ = _ := integral_integral_swap hG



end Problem
