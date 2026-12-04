```lean
open MeasureTheory Set Filter

private abbrev RestartSpace := EuclideanSpace ℝ (Fin 3)

private noncomputable def restartWeight (x : RestartSpace) : ℝ :=
  (1 + ‖x‖) ^ (-(9 : ℝ))

private theorem restartWeight_int : Integrable restartWeight :=
  integrable_one_add_norm (by norm_num [RestartSpace])

private theorem restartWeight_nn (x : RestartSpace) : 0 ≤ restartWeight x :=
  Real.rpow_nonneg (by positivity : 0 ≤ 1 + ‖x‖) _

set_option maxHeartbeats 1600000 in
private theorem restart_force_L3 {f : RestartSpace → ℝ → RestartSpace}
    (hf : AdmissibleForce f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0,
      Integrable (fun x => ‖f x t‖^3) ∧
      lpNorm (fun x => f x t) 3 volume ≤ B / (1+t)^3 := by
  obtain ⟨C, hC, hpt⟩ := Problem.force_slice_pointwise hf
  let W := (∫ x, restartWeight x) ^ ((3:ℝ)⁻¹)
  have hw0 : 0 ≤ ∫ x, restartWeight x := integral_nonneg restartWeight_nn
  refine ⟨C*W, mul_nonneg hC (Real.rpow_nonneg hw0 _), ?_⟩
  intro t ht
  let d := C / (1+t)^3
  have hd : 0 ≤ d := div_nonneg hC (by positivity)
  have hm (x : RestartSpace) : ‖f x t‖^3 ≤ d^3 * restartWeight x := calc
    _ ≤ (d / (1+‖x‖)^3)^3 := pow_le_pow_left₀ (norm_nonneg _) (hpt x t ht) 3
    _ = _ := by
      unfold restartWeight
      rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, div_pow, ← pow_mul]
      norm_num [div_eq_mul_inv]
  have hfc := Problem.force_slice_continuous hf ht
  have hg := restartWeight_int.const_mul (d^3)
  have hi : Integrable (fun x => ‖f x t‖^3) := by
    apply hg.mono' (hfc.norm.pow 3).aestronglyMeasurable
    filter_upwards with x
    change ‖‖f x t‖ ^ 3‖ ≤ d^3 * restartWeight x
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
    exact hm x
  refine ⟨hi, ?_⟩
  have hI : (∫ x, ‖f x t‖^3) ≤ d^3 * ∫ x, restartWeight x := calc
    _ ≤ ∫ x, d^3 * restartWeight x := integral_mono hi hg hm
    _ = _ := integral_const_mul _ _
  have hroot : (d^3) ^ ((3:ℝ)⁻¹) = d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd]
    norm_num
  have h3 : (3 : ENNReal).toReal = (3:ℝ) := by norm_num
  calc
    _ = (∫ x, ‖f x t‖^3) ^ ((3:ℝ)⁻¹) := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
        hfc.aestronglyMeasurable, h3]
      simp only [Real.rpow_ofNat]
    _ ≤ (d^3 * ∫ x, restartWeight x) ^ ((3:ℝ)⁻¹) :=
      Real.rpow_le_rpow (integral_nonneg fun x => pow_nonneg (norm_nonneg _) 3) hI (by positivity)
    _ = d * W := by rw [Real.mul_rpow (pow_nonneg hd _) hw0, hroot]
    _ = _ := by dsimp only [d]; ring

private theorem restart_time_weight {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => 1 / (1+t)^3) (Ioi a) ∧
    (∫ t in Ioi a, 1 / (1+t)^3) = 1 / (2 * (1+a)^2) := by
  let G := (Ioi (1+a)).indicator (fun y : ℝ => y ^ (-(3:ℝ)))
  have hp : 0 < 1+a := by linarith
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hp)
  have hshift : (Ioi a).indicator (fun t : ℝ => 1 / (1+t)^3) =
      G ∘ (fun t : ℝ => 1+t) := by
    funext t
    by_cases ht : a < t
    · have h₁ : t ∈ Ioi a := ht
      have h₂ : 1+t ∈ Ioi (1+a) := add_lt_add_left ht 1
      simp only [G, Function.comp_apply, indicator_of_mem h₁, indicator_of_mem h₂]
      rw [Real.rpow_neg (by linarith : 0 ≤ 1+t), Real.rpow_ofNat, one_div]
    · have h₁ : t ∉ Ioi a := ht
      have h₂ : 1+t ∉ Ioi (1+a) := fun h => ht (lt_of_add_lt_add_left h)
      simp only [G, Function.comp_apply, indicator_of_notMem h₁, indicator_of_notMem h₂]
  constructor
  · apply (integrable_indicator_iff measurableSet_Ioi).mp
    rw [hshift]
    exact ((measurePreserving_add_left volume (1:ℝ)).integrable_comp_emb
      (MeasurableEquiv.addLeft (1:ℝ)).measurableEmbedding).mpr hG
  · rw [← integral_indicator measurableSet_Ioi, hshift]
    calc
      _ = ∫ y, G y := integral_add_left_eq_self G 1
      _ = ∫ y in Ioi (1+a), y ^ (-(3:ℝ)) := integral_indicator measurableSet_Ioi
      _ = _ := by
        rw [integral_Ioi_rpow_of_lt (by norm_num) hp,
          show -(3:ℝ)+1 = -(2:ℝ) by norm_num, Real.rpow_neg hp.le, Real.rpow_ofNat]
        field_simp [hp.ne'] <;> ring

private theorem restart_projected_tail {f : RestartSpace → ℝ → RestartSpace}
    (hf : AdmissibleForce f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (D a : ℝ) (g : ℝ → ℝ), 0 ≤ D → 0 ≤ a →
      AEStronglyMeasurable g (volume.restrict (Ioi a)) →
      (∀ t > a, 0 ≤ g t ∧ g t ≤ D * lpNorm (fun x => f x t) 3 volume) →
      IntegrableOn g (Ioi a) ∧ (∫ t in Ioi a, g t) ≤ D*B / (2 * (1+a)^2) := by
  obtain ⟨B,hB,hf3⟩ := restart_force_L3 hf
  refine ⟨B,hB,?_⟩
  intro D a g hD ha hg hb
  obtain ⟨hi,he⟩ := restart_time_weight ha
  have hmaj : ∀ᵐ t ∂volume.restrict (Ioi a), ‖g t‖ ≤ (D*B) * (1/(1+t)^3) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hh := hb t ht
    rw [Real.norm_eq_abs, abs_of_nonneg hh.1]
    calc
      _ ≤ D * (B / (1+t)^3) := hh.2.trans
        (mul_le_mul_of_nonneg_left (hf3 t (ha.trans (le_of_lt ht))).2 hD)
      _ = _ := by ring
  have hi' := hi.const_mul (D*B)
  have hgi : IntegrableOn g (Ioi a) := hi'.mono' hg hmaj
  refine ⟨hgi, ?_⟩
  calc
    _ ≤ ∫ t in Ioi a, (D*B) * (1/(1+t)^3) := integral_mono_ae hgi hi'
      (hmaj.mono fun t h => (le_abs_self (g t)).trans h)
    _ = _ := by rw [integral_const_mul, he]; ring
```
