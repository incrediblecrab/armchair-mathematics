```lean
open MeasureTheory Set in
theorem scaled_offdiagonal_packet_bound
    {T ξ A B : ℝ} (hT : 0 < T) (hA : 0 ≤ A)
    (hgap : T ≤ (2 * |ξ|) ^ 4)
    (W P : ℕ → ℝ → ℂ)
    (hW : ∀ j ≤ 48, ∀ x ∈ Icc (1 : ℝ) 2,
      HasDerivAt (W j) (W (j + 1) x) x)
    (hP : ∀ j ≤ 48, ∀ x ∈ Icc (1 : ℝ) 2,
      HasDerivAt (P j) (P (j + 1) x) x)
    (hend : ∀ j < 48, W j 1 = 0 ∧ W j 2 = 0)
    (hWb : ∀ j ≤ 48, ∀ x ∈ Icc (1 : ℝ) 2, ‖W j x‖ ≤ A)
    (hPb : ∀ j ≤ 48, ∀ x ∈ Icc (1 : ℝ) 2, ‖P j x‖ ≤ B * T ^ 8) :
    ‖(T : ℂ) * (∫ x in (1 : ℝ)..2,
        W 0 x * P 0 x * Complex.exp ((x : ℂ) * ((ξ : ℂ) * Complex.I)))‖
      ≤ 4 ^ 48 * A * B / T ^ 3 := by
  let a : ℂ := (ξ : ℂ) * Complex.I
  let E (x : ℝ) := Complex.exp ((x : ℂ) * a)
  have he (x : ℝ) : HasDerivAt E (E x * a) x := by
    have hc := (Complex.hasDerivAt_exp ((x : ℂ) * a)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).mul_const a)
    first
    | simpa [E, Function.comp_def] using hc.comp_ofReal
    | simpa [E, Function.comp_def] using hc.comp_ofReal x
    | have hr : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 x := by
        first
        | simpa using (hasDerivAt_id x).ofReal_comp
        | exact Complex.hasDerivAt_ofReal x
      simpa [E, Function.comp_def] using (hr.mul_const a).cexp
  have he₁ (x : ℝ) : ‖E x‖ = 1 := by
    simp [E, a, Complex.norm_exp, Complex.mul_re]
  have ha : ‖a‖ = |ξ| := by simp [a, Real.norm_eq_abs]
  let f (i j : ℕ) (x : ℝ) := W i x * P j x * E x
  let L (i j : ℕ) := ∫ x in (1 : ℝ)..2, f i j x
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have hint (i j : ℕ) (hi : i ≤ 48) (hj : j ≤ 48) :
      IntervalIntegrable (f i j) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h12]
    intro x hx
    exact (((hW i hi x hx).continuousAt.mul (hP j hj x hx).continuousAt).mul
      (he x).continuousAt).continuousWithinAt
  have hbase (i j : ℕ) (hi : i ≤ 48) (hj : j ≤ 48) :
      ‖L i j‖ ≤ A * (B * T ^ 8) := by
    have hb (x : ℝ) (hx : x ∈ Icc (1 : ℝ) 2) : ‖f i j x‖ ≤ A * (B * T ^ 8) := by
      simpa only [f, norm_mul, he₁, mul_one] using
        mul_le_mul (hWb i hi x hx) (hPb j hj x hx) (norm_nonneg _) hA
    calc
      ‖L i j‖ ≤ ∫ x in (1 : ℝ)..2, ‖f i j x‖ := by
        dsimp only [L]
        rw [intervalIntegral.integral_of_le h12, intervalIntegral.integral_of_le h12]
        exact norm_integral_le_integral_norm _
      _ ≤ ∫ _ in (1 : ℝ)..2, A * (B * T ^ 8) := by
        apply intervalIntegral.integral_mono_on h12 (hint i j hi hj).norm intervalIntegrable_const
        intro x hx
        first | exact hb x hx | exact hb x ⟨hx.1.le, hx.2⟩
      _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul] <;> ring
  have hrec (i j : ℕ) (hi : i < 48) (hj : j < 48) :
      a * L i j = -(L (i + 1) j + L i (j + 1)) := by
    have hd (x : ℝ) (hx : x ∈ Icc (1 : ℝ) 2) :
        HasDerivAt (f i j)
          ((f (i + 1) j x + f i (j + 1) x) + a * f i j x) x := by
      convert (((hW i hi.le x hx).mul (hP j hj.le x hx)).mul (he x)) using 1 <;>
        dsimp [f] <;> ring
    have h₁ := hint (i + 1) j (by omega) hj.le
    have h₂ := hint i (j + 1) hi.le (by omega)
    have h₃ : IntervalIntegrable (fun x => a * f i j x) volume 1 2 :=
      (hint i j hi.le hj.le).const_mul a
    have hFTC : (∫ x in (1 : ℝ)..2,
        (f (i + 1) j x + f i (j + 1) x) + a * f i j x) = f i j 2 - f i j 1 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro x hx
        exact hd x (by simpa only [uIcc_of_le h12] using hx)
      · exact (h₁.add h₂).add h₃
    rw [intervalIntegral.integral_add (h₁.add h₂) h₃, intervalIntegral.integral_add h₁ h₂,
      intervalIntegral.integral_const_mul] at hFTC
    change L (i + 1) j + L i (j + 1) + a * L i j = f i j 2 - f i j 1 at hFTC
    have hz : f i j 2 - f i j 1 = 0 := by
      simp [f, (hend i hi).1, (hend i hi).2]
    rw [hz] at hFTC
    linear_combination hFTC
  have hpow (d : ℕ) : ∀ i j : ℕ, i + j + d ≤ 48 →
      ‖L i j‖ * ‖a‖ ^ d ≤ 2 ^ d * (A * (B * T ^ 8)) := by
    induction d with
    | zero =>
      intro i j hij
      simpa using hbase i j (by omega) (by omega)
    | succ d ih =>
      intro i j hij
      have hn := congrArg (fun z : ℂ => ‖z‖) (hrec i j (by omega) (by omega))
      simp only [norm_mul, norm_neg] at hn
      calc
        ‖L i j‖ * ‖a‖ ^ (d + 1) = (‖a‖ * ‖L i j‖) * ‖a‖ ^ d := by
          rw [pow_succ]; ring
        _ ≤ (‖L (i + 1) j‖ + ‖L i (j + 1)‖) * ‖a‖ ^ d :=
          mul_le_mul_of_nonneg_right (hn.le.trans (norm_add_le _ _)) (by positivity)
        _ ≤ 2 ^ (d + 1) * (A * (B * T ^ 8)) := by
          rw [add_mul, pow_succ]
          linarith only [ih (i + 1) j (by omega), ih i (j + 1) (by omega)]
  have hn := hpow 48 0 0 (by decide)
  rw [ha] at hn
  have hp : T ^ 12 ≤ (2 * |ξ|) ^ 48 := by
    calc
      T ^ 12 ≤ ((2 * |ξ|) ^ 4) ^ 12 := pow_le_pow_left₀ hT.le hgap 12
      _ = _ := by ring
  have hm : ‖L 0 0‖ * T ^ 12 ≤ 4 ^ 48 * A * B * T ^ 8 := by
    calc
      ‖L 0 0‖ * T ^ 12 ≤ ‖L 0 0‖ * (2 * |ξ|) ^ 48 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = 2 ^ 48 * (‖L 0 0‖ * |ξ| ^ 48) := by ring
      _ ≤ 2 ^ 48 * (2 ^ 48 * (A * (B * T ^ 8))) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      _ = _ := by ring
  change ‖(T : ℂ) * L 0 0‖ ≤ _
  have htcast : ‖(T : ℂ)‖ = T := by simp [Real.norm_eq_abs, abs_of_pos hT]
  rw [norm_mul, htcast]
  apply (le_div_iff₀ (pow_pos hT 3)).mpr
  calc
    T * ‖L 0 0‖ * T ^ 3 = (‖L 0 0‖ * T ^ 12) / T ^ 8 := by
      field_simp [hT.ne'] <;> ring
    _ ≤ _ := (div_le_iff₀ (pow_pos hT 8)).mpr hm
```
