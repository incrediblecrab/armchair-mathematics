```lean
namespace SwirlWinding

theorem endpoint_winding_cost {F dF : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (horder : F b ≤ F a)
    (hF : ∀ q ∈ uIcc a b, HasDerivAt F (dF q) q)
    (hd : ContinuousOn dF (uIcc a b))
    (hpos : ∀ q ∈ Icc a b, 0 ≤ F q)
    (hK : ∀ q ∈ Icc a b, |dF q| ≤ K) :
    (F a - F b) ^ 2 ≤ 2 * K * ∫ q in a..b, F q := by
  have cF : ContinuousOn F (uIcc a b) :=
    fun q hq => (hF q hq).continuousAt.continuousWithinAt
  have hD (q : ℝ) (hq : q ∈ uIcc a b) :
      HasDerivAt (fun s => -(F s ^ 2)) (2 * F q * (-dF q)) q := by
    convert ((hF q hq).pow 2).neg using 1 <;> simp <;> ring
  have cg : ContinuousOn (fun q => 2 * F q * (-dF q)) (uIcc a b) :=
    (continuousOn_const.mul cF).mul hd.neg
  have cu : ContinuousOn (fun q => (2 * K) * F q) (uIcc a b) :=
    continuousOn_const.mul cF
  have hi : (∫ q in a..b, 2 * F q * (-dF q)) ≤ ∫ q in a..b, (2 * K) * F q :=
    intervalIntegral.integral_mono_on hab cg.intervalIntegrable cu.intervalIntegrable
      (fun q hq => calc
        2 * F q * (-dF q) ≤ (2 * F q) * K :=
          mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hK q hq))
            (mul_nonneg (by norm_num) (hpos q hq))
        _ = (2 * K) * F q := by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD cg.intervalIntegrable,
    intervalIntegral.integral_const_mul] at hi
  have hp := mul_nonneg (hpos b ⟨hab, le_rfl⟩) (sub_nonneg.mpr horder)
  nlinarith only [hi, hp]

theorem accumulated_swirl_energy {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SFinite μ] (g : A → ℝ) (r : A → ℝ → ℝ) {t E : ℝ} (ht : 0 ≤ t)
    (ip : Integrable (Function.uncurry (fun y s => (g y / r y s) ^ 2))
      (μ.prod (volume.restrict (Ioc 0 t))))
    (it : IntervalIntegrable (fun s => (2 * Real.pi) * ∫ y, (g y / r y s) ^ 2 ∂μ)
      volume 0 t)
    (hE : ∀ s ∈ Icc 0 t, (2 * Real.pi) * (∫ y, (g y / r y s) ^ 2 ∂μ) ≤ E) :
    2 * Real.pi * (∫ y, g y * (∫ s in 0..t, g y / (r y s) ^ 2) ∂μ) ≤ E * t := by
  have hline (y : A) : g y * (∫ s in 0..t, g y / (r y s) ^ 2) =
      ∫ s in 0..t, (g y / r y s) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    rw [div_pow]
    ring
  have hs : (∫ y, (∫ s in 0..t, (g y / r y s) ^ 2) ∂μ) =
      ∫ s in 0..t, ∫ y, (g y / r y s) ^ 2 ∂μ := by
    simp only [intervalIntegral.integral_of_le ht]
    exact integral_integral_swap ip
  have hi : (∫ s in 0..t, (2 * Real.pi) * ∫ y, (g y / r y s) ^ 2 ∂μ) ≤
      ∫ _s in 0..t, E :=
    intervalIntegral.integral_mono_on ht it intervalIntegrable_const hE
  simp_rw [hline]
  rw [hs]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, mul_comm t E] at hi
  exact hi

theorem band_winding_cost {G : Set ℝ} {D A : ℝ → ℝ} {K E t : ℝ}
    (hG : MeasurableSet G) (hg : ∀ g ∈ G, 0 ≤ g) (hK : 0 ≤ K)
    (hD : IntegrableOn (fun g => g * D g ^ 2) G)
    (hA : IntegrableOn (fun g => g * A g) G)
    (hleg : ∀ g ∈ G, D g ^ 2 ≤ 2 * K * A g)
    (henergy : 2 * Real.pi * (∫ g in G, g * A g) ≤ E * t) :
    Real.pi * (∫ g in G, g * D g ^ 2) ≤ K * (E * t) := by
  have hAi : Integrable (fun g => g * A g) (volume.restrict G) := hA
  have hi : (∫ g in G, g * D g ^ 2) ≤ ∫ g in G, (2 * K) * (g * A g) := by
    apply integral_mono_ae hD (hAi.const_mul _)
    filter_upwards [ae_restrict_mem hG] with g hmem
    calc
      g * D g ^ 2 ≤ g * (2 * K * A g) :=
        mul_le_mul_of_nonneg_left (hleg g hmem) (hg g hmem)
      _ = (2 * K) * (g * A g) := by ring
  rw [integral_const_mul] at hi
  calc
    _ ≤ Real.pi * ((2 * K) * ∫ g in G, g * A g) :=
      mul_le_mul_of_nonneg_left hi Real.pi_pos.le
    _ = K * (2 * Real.pi * ∫ g in G, g * A g) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy hK

noncomputable def horizontalDensity (h r : ℝ) : ℝ :=
  6 * h / (r * Real.sqrt (r ^ 2 + h ^ 2) ^ 5)

theorem weighted_initial_winding_rate {r : ℝ → ℝ} {q dr g z : ℝ}
    (hr : HasDerivAt r dr q) (hp : 0 < r q) :
    (3 * r q ^ 2 * z / Real.sqrt (r q ^ 2 + z ^ 2) ^ 5) *
      deriv (fun s => g / r s ^ 2) q = -g * horizontalDensity z (r q) * dr := by
  have he : (fun s => g / r s ^ 2) = ((fun _ : ℝ => g) / r ^ 2) := by
    funext s
    simp only [Pi.div_apply, Pi.pow_apply]
  have hd := (hasDerivAt_const q g).div (hr.pow 2) (pow_ne_zero 2 hp.ne')
  have hs : 0 < Real.sqrt (r q ^ 2 + z ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [he, hd.deriv]
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul, zero_sub]
  unfold horizontalDensity
  field_simp [hp.ne', hs.ne'] <;> ring

private theorem density_cont {a b h : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h) :
    ContinuousOn (horizontalDensity h) (uIcc a b) := by
  rw [uIcc_of_le hab]
  intro r hr
  have hr' : 0 < r := ha.trans_le hr.1
  unfold horizontalDensity
  fun_prop (disch := positivity)

private theorem density_lower {r h R M c : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hR : r ≤ R) (hM : 0 ≤ M)
    (hs : r ^ 2 + h ^ 2 ≤ M ^ 2) (hc : 0 ≤ c)
    (hb : c * (R * M ^ 5) ≤ 6 * h) : c ≤ horizontalDensity h r := by
  have hs' : Real.sqrt (r ^ 2 + h ^ 2) ≤ M :=
    (Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq hM)
  have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs' 5
  have hd := mul_le_mul hR hp (by positivity) (hr.le.trans hR)
  unfold horizontalDensity
  exact (le_div_iff₀ (by positivity)).2 ((mul_le_mul_of_nonneg_left hd hc).trans hb)

theorem overhang_strain_test :
    (1 / 128 : ℝ) ≤
      (∫ r in (1 : ℝ)..(3 / 2), horizontalDensity 2 r) -
        (∫ r in (1 : ℝ)..2, horizontalDensity 4 r) ∧
    -(∫ r in (3 / 2 : ℝ)..2, horizontalDensity 2 r) ≤ -(1 / 128 : ℝ) := by
  have lo (r : ℝ) (hr : r ∈ Icc 1 (3 / 2 : ℝ)) :
      (1 / 16 : ℝ) ≤ horizontalDensity 2 r := by
    apply density_lower (R := 3 / 2) (M := 5 / 2)
      (by linarith only [hr.1]) (by norm_num) hr.2 (by norm_num) _ (by norm_num) (by norm_num)
    nlinarith only [mul_self_le_mul_self (show 0 ≤ r by linarith only [hr.1]) hr.2]
  have hi (r : ℝ) (hr : r ∈ Icc 1 (2 : ℝ)) :
      horizontalDensity 4 r ≤ 3 / 128 := by
    have hr' : 0 < r := by linarith only [hr.1]
    have hs : (4 : ℝ) ≤ Real.sqrt (r ^ 2 + (4 : ℝ) ^ 2) := calc
      _ = Real.sqrt ((4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg r])
    have hd := mul_le_mul hr.1 (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hs 5)
      (by norm_num) hr'.le
    unfold horizontalDensity
    apply (div_le_iff₀ (by positivity)).2
    calc
      (6 : ℝ) * 4 = (3 / 128) * (1 * 4 ^ 5) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by norm_num)
  have mid (r : ℝ) (hr : r ∈ Icc (3 / 2 : ℝ) 2) :
      (1 / 64 : ℝ) ≤ horizontalDensity 2 r := by
    apply density_lower (R := 2) (M := 3)
      (by linarith only [hr.1]) (by norm_num) hr.2 (by norm_num) _ (by norm_num) (by norm_num)
    nlinarith only [mul_self_le_mul_self (show 0 ≤ r by linarith only [hr.1]) hr.2]
  have h₁ : (∫ _r in (1 : ℝ)..(3 / 2), (1 / 16 : ℝ)) ≤
      ∫ r in (1 : ℝ)..(3 / 2), horizontalDensity 2 r :=
    intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (density_cont (by norm_num) (by norm_num) (by norm_num)).intervalIntegrable lo
  have h₂ : (∫ r in (1 : ℝ)..2, horizontalDensity 4 r) ≤
      ∫ _r in (1 : ℝ)..2, (3 / 128 : ℝ) :=
    intervalIntegral.integral_mono_on (by norm_num)
      (density_cont (by norm_num) (by norm_num) (by norm_num)).intervalIntegrable
      intervalIntegrable_const hi
  have h₃ : (∫ _r in (3 / 2 : ℝ)..2, (1 / 64 : ℝ)) ≤
      ∫ r in (3 / 2 : ℝ)..2, horizontalDensity 2 r :=
    intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (density_cont (by norm_num) (by norm_num) (by norm_num)).intervalIntegrable mid
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h₁ h₂ h₃
  constructor <;> linarith only [h₁, h₂, h₃]

end SwirlWinding
```
