```lean
open MeasureTheory Set
open scoped ENNReal

theorem cylinder_envelope_cubic {X T V : Type*}
    [MeasurableSpace X] [MeasurableSpace T] [NormedAddCommGroup V]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure T} [SFinite ν]
    {g : X × T → V} {F : T → ℝ}
    (hg : AEStronglyMeasurable g (μ.prod ν)) (hF : Integrable (fun t => F t ^ 3) ν)
    (hbound : ∀ᵐ z ∂μ.prod ν, ‖g z‖ ≤ F z.2) :
    Integrable (fun z => ‖g z‖ ^ 3) (μ.prod ν) ∧
      (∫ z, ‖g z‖ ^ 3 ∂μ.prod ν) ≤ (μ univ).toReal * ∫ t, F t ^ 3 ∂ν := by
  have hmajor : Integrable (fun z : X × T => (1:ℝ) * F z.2 ^ 3) (μ.prod ν) :=
    (integrable_const (μ := μ) (1:ℝ)).mul_prod hF
  have hle : ∀ᵐ z ∂μ.prod ν, ‖g z‖ ^ 3 ≤ 1 * F z.2 ^ 3 := by
    filter_upwards [hbound] with z hz
    simpa only [one_mul] using pow_le_pow_left₀ (norm_nonneg _) hz 3
  have hgi : Integrable (fun z => ‖g z‖ ^ 3) (μ.prod ν) := by
    apply hmajor.mono' (hg.norm.pow 3)
    filter_upwards [hle] with z hz
    change ‖‖g z‖ ^ 3‖ ≤ 1 * F z.2 ^ 3
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
    exact hz
  refine ⟨hgi, (integral_mono_ae hgi hmajor hle).trans_eq ?_⟩
  rw [integral_prod_mul (fun _ : X => (1:ℝ)) (fun t => F t ^ 3)]
  simp [Measure.real]

theorem cylinder_kernel_commutator {X V : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {μ : Measure X} (x : X) (K χ : X → ℝ) (w : X → V) {L : ℝ}
    (hχ : ∀ y, ‖χ y - χ x‖ ≤ L * ‖x - y‖)
    (hi : Integrable (fun y => K (x-y) • (χ y • w y)) μ)
    (ho : Integrable (fun y => χ x • (K (x-y) • w y)) μ)
    (hd : Integrable (fun y => ‖K (x-y)‖ * (L * ‖x-y‖) * ‖w y‖) μ) :
    ‖(∫ y, K (x-y) • (χ y • w y) ∂μ) - χ x • ∫ y, K (x-y) • w y ∂μ‖ ≤
      ∫ y, ‖K (x-y)‖ * (L * ‖x-y‖) * ‖w y‖ ∂μ := by
  have hout : (∫ y, χ x • (K (x-y) • w y) ∂μ) = χ x • ∫ y, K (x-y) • w y ∂μ :=
    integral_smul _ _
  rw [← hout, ← integral_sub hi ho]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) hd ?_)
  filter_upwards with y
  change ‖K (x-y) • (χ y • w y) - χ x • (K (x-y) • w y)‖ ≤ _
  rw [smul_smul, smul_smul, ← sub_smul, mul_comm (χ x) (K (x-y)), ← mul_sub,
    norm_smul, norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hχ y) (norm_nonneg _))
    (norm_nonneg _)

theorem cylinder_slice_interpolation {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} {g : X → V} (h₂ : MemLp g 2 μ) (h₆ : MemLp g 6 μ) :
    (∫ x, ‖g x‖ ^ 3 ∂μ) ≤
      (∫ x, ‖g x‖ ^ 2 ∂μ) ^ (3/4 : ℝ) * (∫ x, ‖g x‖ ^ 6 ∂μ) ^ (1/4 : ℝ) := by
  let B : X → ℝ := fun x => ‖g x‖ ^ (3/2 : ℝ)
  have hmem (p : ℝ) (hp : MemLp g (ENNReal.ofReal p) μ) :
      MemLp B (ENNReal.ofReal (p / (3/2))) μ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 3/2)]
    have hr : ENNReal.ofReal (3/2 : ℝ) ≠ 0 := by positivity
    simpa only [B, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3/2)] using
      (memLp_norm_rpow_iff (p := ENNReal.ofReal p) hp.aestronglyMeasurable hr
        ENNReal.ofReal_ne_top).2 hp
  have hB₁ := hmem 2 (by simpa using h₂)
  have hB₂ := hmem 6 (by simpa using h₆)
  rw [show (2:ℝ)/(3/2) = 4/3 by norm_num] at hB₁
  rw [show (6:ℝ)/(3/2) = 4 by norm_num] at hB₂
  have hn : 0 ≤ᵐ[μ] B := Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := 4/3) (q := 4) (Real.holderConjugate_iff.mpr (by norm_num)) hn hn hB₁ hB₂
  have hr (m : ℝ) (n : ℕ) (hm : (3/2 : ℝ)*m = n) :
      (fun x => B x ^ m) = (fun x => ‖g x‖ ^ n) := by
    funext x
    dsimp [B]
    rw [← Real.rpow_mul (norm_nonneg _), hm, Real.rpow_natCast]
  have hprod : (fun x => B x * B x) = (fun x => ‖g x‖ ^ 3) := by
    funext x
    calc
      _ = B x ^ (2:ℝ) := by rw [Real.rpow_two, pow_two]
      _ = _ := congrFun (hr 2 3 (by norm_num)) x
  rw [hprod, hr (4/3) 2 (by norm_num), hr 4 6 (by norm_num),
    show (1:ℝ)/(4/3) = 3/4 by norm_num] at hh
  exact hh
```
