```lean
private theorem reflected_force_meas (f : V → ℝ → V) (hf : AdmissibleForce f) :
    StronglyMeasurable (fun t : ℝ => ∫ x, ‖f x |t|‖ ^ 2) := by
  have hg : Continuous (fun z : V × ℝ => (z.1, |z.2|)) :=
    continuous_fst.prodMk continuous_snd.abs
  have hs : ∀ z : V × ℝ, (z.1, |z.2|) ∈ (univ : Set V) ×ˢ Ici (0 : ℝ) :=
    fun z => ⟨mem_univ _, abs_nonneg z.2⟩
  have hc : Continuous (fun z : V × ℝ => f z.1 |z.2|) :=
    hf.smooth.continuousOn.comp_continuous hg hs
  have hm := (hc.norm.pow 2).stronglyMeasurable
  first
  | exact hm.integral_prod_left
  | exact hm.integral_prod_right
  | exact hm.integral_prod_left'
  | exact hm.integral_prod_right'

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
  have hi : IntegrableOn (fun t : ℝ => t ^ (-4 : ℝ)) (Ioi T) := by
    first
    | exact integrableOn_Ioi_rpow_of_lt (by norm_num) hT
    | exact?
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
  norm_num <;> field_simp [hT.ne'] <;> ring
```
