```lean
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
```
