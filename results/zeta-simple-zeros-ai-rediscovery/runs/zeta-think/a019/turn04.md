```lean
namespace ShortMollifier

open MeasureTheory

private theorem log_gap {p q : ℕ} {Y : ℝ} (hY : 1 ≤ Y)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hne : p ≠ q)
    (hprod : (p : ℝ) * q ≤ Y^2) :
    1 / (2*Y) ≤ |Real.log ((p : ℝ) / q)| := by
  have side {a b : ℝ} (ha : 1 ≤ a) (hab : a+1 ≤ b) (hm : b*a ≤ Y^2) :
      1 / (2*Y) ≤ Real.log b - Real.log a := by
    have ha₀ : 0 < a := by linarith
    have ha₁ : 0 < a+1 := by linarith
    have haY : a ≤ Y := by
      by_contra! h
      have hs := mul_self_lt_mul_self (show 0 ≤ Y by linarith) h
      have ht := mul_le_mul_of_nonneg_right (show a ≤ b by linarith) ha₀.le
      nlinarith only [hm, hs, ht]
    have ht := Real.log_le_sub_one_of_pos (div_pos ha₀ ha₁)
    rw [Real.log_div ha₀.ne' ha₁.ne',
      show a/(a+1)-1 = -(1/(a+1)) by field_simp [ha₁.ne'] <;> ring] at ht
    have hd : 1 / (2*Y) ≤ 1 / (a+1) :=
      one_div_le_one_div_of_le ha₁ (by linarith)
    linarith only [ht, hd, Real.log_le_log ha₁ hab]
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [Real.log_div (by linarith : (p : ℝ) ≠ 0) (by linarith : (q : ℝ) ≠ 0)]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_sub_comm]
    have hd : (p : ℝ)+1 ≤ q := by exact_mod_cast (show p+1 ≤ q by omega)
    exact (side hp' hd (by simpa only [mul_comm (q : ℝ) (p : ℝ)] using hprod)).trans
      (le_abs_self _)
  · have hd : (q : ℝ)+1 ≤ p := by exact_mod_cast (show q+1 ≤ p by omega)
    exact (side hq' hd hprod).trans (le_abs_self _)

private theorem exp_linear_deriv (c : ℂ) (u : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
      (c * Complex.exp (c * (u : ℂ))) u := by
  have hl : HasDerivAt (fun z : ℂ => c*z) c (u : ℂ) := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id (u : ℂ)).const_mul c
  have he : HasDerivAt (fun z : ℂ => Complex.exp (c*z))
      (c * Complex.exp (c * (u : ℂ))) (u : ℂ) := by
    simpa only [Function.comp_def, mul_comm (Complex.exp (c * (u : ℂ))) c] using
      (Complex.hasDerivAt_exp (c * (u : ℂ))).comp (u : ℂ) hl
  first
  | exact he.comp_ofReal
  | simpa [Function.comp_def] using he.comp_ofReal
  | have hι : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) u := by
      first | exact Complex.ofRealCLM.hasDerivAt | exact Complex.hasDerivAt_ofReal | exact?
    simpa [Function.comp_def] using he.scomp u hι

private theorem integrated_parts (w : ℝ) (r : ℕ) (W : ℕ → ℝ → ℂ)
    (hw : ∀ j ≤ r, Continuous (W j))
    (hd : ∀ j < r, ∀ u, HasDerivAt (W j) (W (j+1) u) u)
    (hb : ∀ j < r, W j 1 = 0 ∧ W j 2 = 0) :
    |w|^r * ‖∫ u : ℝ in 1..2, W 0 u *
      Complex.exp (Complex.I * (w : ℂ) * (u : ℂ))‖ ≤
      ∫ u : ℝ in 1..2, ‖W r u‖ := by
  let c : ℂ := Complex.I * (w : ℂ)
  let E (u : ℝ) := Complex.exp (c * (u : ℂ))
  let J (j : ℕ) : ℂ := ∫ u : ℝ in 1..2, W j u * E u
  have he (u : ℝ) : HasDerivAt E (c * E u) u := exp_linear_deriv c u
  have hec : Continuous E := continuous_iff_continuousAt.mpr fun u => (he u).continuousAt
  have hunit (u : ℝ) : ‖E u‖ = 1 := by
    simp [E, c, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hc : ‖c‖ = |w| := by simp [c, Real.norm_eq_abs]
  have hcont (j : ℕ) (hj : j ≤ r) : Continuous (fun u => W j u * E u) :=
    (hw j hj).mul hec
  have step (j : ℕ) (hj : j < r) : ‖c‖ * ‖J j‖ = ‖J (j+1)‖ := by
    have h₁ := hcont (j+1) (by omega)
    have h₂ : Continuous (fun u => c * (W j u * E u)) :=
      continuous_const.mul (hcont j hj.le)
    have df (u : ℝ) : HasDerivAt (fun t => W j t * E t)
        (W (j+1) u * E u + c * (W j u * E u)) u := by
      convert (hd j hj u).mul (he u) using 1 <;> first | rfl | ring
    have hs : J (j+1) + c * J j = 0 := by
      calc
        _ = ∫ u : ℝ in 1..2, W (j+1) u * E u + c * (W j u * E u) := by
          rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _)
            (h₂.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
        _ = W j 2 * E 2 - W j 1 * E 1 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => df u)
            ((h₁.add h₂).intervalIntegrable _ _)
        _ = 0 := by simp [(hb j hj).1, (hb j hj).2]
    have hs' : c * J j = -J (j+1) := by linear_combination hs
    simpa only [norm_mul, norm_neg] using congrArg norm hs'
  have iter (j : ℕ) : j ≤ r → ‖c‖^j * ‖J 0‖ = ‖J j‖ := by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [pow_succ', mul_assoc, ih (by omega)]
      exact step j (by omega)
  change |w|^r * ‖J 0‖ ≤ _
  calc
    _ = ‖J r‖ := by simpa only [hc] using iter r le_rfl
    _ ≤ ∫ u : ℝ in 1..2, ‖W r u * E u‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ = _ := by simp only [norm_mul, hunit, mul_one]

/-- Off-diagonal estimate with a separate smooth amplitude for each frequency.
For `p = h*m`, `q = k*n`, only the product `h*k*m*n` needs bounding.
In particular `h,k ≤ T^0.499` and `m*n ≤ T^1.001` allow `Y = T^0.9995`. -/
theorem off_diagonal_integral_bound {ι : Type*} (s : Finset ι) (p q : ι → ℕ)
    (W : ι → ℕ → ℝ → ℂ) (r : ℕ) {T Y : ℝ} (hT : 0 < T) (hY : 1 ≤ Y)
    (hindex : ∀ i ∈ s, 1 ≤ p i ∧ 1 ≤ q i ∧ p i ≠ q i ∧
      (p i : ℝ) * q i ≤ Y^2)
    (hw : ∀ i ∈ s, ∀ j ≤ r, Continuous (W i j))
    (hd : ∀ i ∈ s, ∀ j < r, ∀ u, HasDerivAt (W i j) (W i (j+1) u) u)
    (hb : ∀ i ∈ s, ∀ j < r, W i j 1 = 0 ∧ W i j 2 = 0) :
    let w := fun i => T * Real.log ((p i : ℝ) / q i)
    ‖∑ i ∈ s, ∫ u : ℝ in 1..2, W i 0 u *
      Complex.exp (Complex.I * (w i : ℂ) * (u : ℂ))‖ ≤
      (2*Y/T)^r * ∑ i ∈ s, ∫ u : ℝ in 1..2, ‖W i r u‖ := by
  intro w
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hp, hq, hn, hm⟩ := hindex i hi
  have hg := log_gap hY hp hq hn hm
  have hY₀ : 0 < Y := by linarith
  have hscale : 1 ≤ (2*Y/T) * |w i| := by
    change 1 ≤ (2*Y/T) * |T * Real.log ((p i : ℝ) / q i)|
    rw [abs_mul, abs_of_pos hT]
    calc
      1 ≤ |Real.log ((p i : ℝ) / q i)| * (2*Y) := (div_le_iff₀ (by positivity)).mp hg
      _ = _ := by field_simp [hT.ne'] <;> ring
  let z : ℂ := ∫ u : ℝ in 1..2, W i 0 u *
    Complex.exp (Complex.I * (w i : ℂ) * (u : ℂ))
  have hz : |w i|^r * ‖z‖ ≤ ∫ u : ℝ in 1..2, ‖W i r u‖ :=
    integrated_parts (w i) r (W i) (hw i hi) (hd i hi) (hb i hi)
  change ‖z‖ ≤ _
  calc
    ‖z‖ = 1 * ‖z‖ := (one_mul _).symm
    _ ≤ ((2*Y/T) * |w i|)^r * ‖z‖ :=
      mul_le_mul_of_nonneg_right (one_le_pow₀ hscale) (norm_nonneg _)
    _ = (2*Y/T)^r * (|w i|^r * ‖z‖) := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)

end ShortMollifier
```
