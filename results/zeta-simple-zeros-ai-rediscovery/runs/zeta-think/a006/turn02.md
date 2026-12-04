```lean
open MeasureTheory Complex
open scoped BigOperators ComplexConjugate

set_option maxHeartbeats 1200000 in
theorem finite_frequency_mean_square_error
    {ι : Type*} [Fintype ι] (ξ : ι → ℝ) (hξ : Function.Injective ξ)
    (a : ι → ℂ) (A B R : ℝ)
    (hR : ∀ i, (∑ j, |ξ i - ξ j|⁻¹) ≤ R) :
    ‖(∫ t in A..B,
        (∑ i, a i * Complex.exp ((t : ℂ) * ((ξ i : ℂ) * I))) *
        conj (∑ i, a i * Complex.exp ((t : ℂ) * ((ξ i : ℂ) * I)))) -
      ((B - A : ℝ) : ℂ) * (∑ i, a i * conj (a i))‖ ≤
      2 * R * ∑ i, ‖a i‖ ^ 2 := by
  classical
  let E (v t : ℝ) : ℂ := Complex.exp ((t : ℂ) * ((v : ℂ) * I))
  let K (v : ℝ) : ℂ := ∫ t in A..B, E v t
  let D (t : ℝ) : ℂ := ∑ i, a i * E (ξ i) t
  let p (i j : ι) : ℂ := a i * conj (a j)
  change ‖(∫ t in A..B, D t * conj (D t)) -
    ((B - A : ℝ) : ℂ) * (∑ i, p i i)‖ ≤ _
  have hEc (v : ℝ) : Continuous (E v) := by
    dsimp [E]
    fun_prop
  have hEn (v t : ℝ) : ‖E v t‖ = 1 := by
    simp [E, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hprod (x y t : ℝ) : E x t * conj (E y t) = E (x - y) t := by
    unfold E
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp [map_mul] <;> push_cast <;> ring
  have hK0 : K 0 = ((B - A : ℝ) : ℂ) := by
    simp [K, E, intervalIntegral.integral_const, Algebra.smul_def]
  have hK (v : ℝ) (hv : v ≠ 0) : ‖K v‖ ≤ 2 / |v| := by
    let d : ℂ := (v : ℂ) * I
    have hd : d ≠ 0 := by simp [d, hv]
    have hder (t : ℝ) : HasDerivAt (fun y : ℝ => E v y / d) (E v t) t := by
      change HasDerivAt (fun y : ℝ => Complex.exp ((y : ℂ) * d) / d)
        (Complex.exp ((t : ℂ) * d)) t
      first
      | have hz : HasDerivAt (fun z : ℂ => Complex.exp (z * d) / d)
            (Complex.exp ((t : ℂ) * d)) (t : ℂ) := by
          simpa [Function.comp_def, hd] using
            (((Complex.hasDerivAt_exp _).comp (t : ℂ)
              ((hasDerivAt_id (t : ℂ)).mul_const d)).div_const d)
        exact hz.comp_ofReal
      | have ho : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) t := by
          first | simpa using Complex.ofRealCLM.hasDerivAt (x := t) | exact?
        simpa [Function.comp_def, hd] using ((ho.mul_const d).cexp.div_const d)
    have hk : K v = E v B / d - E v A / d := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · exact fun t _ => hder t
      · exact (hEc v).intervalIntegrable _ _
    rw [hk, ← sub_div, norm_div, show ‖d‖ = |v| by simp [d, Real.norm_eq_abs]]
    apply div_le_div_of_nonneg_right _ (abs_nonneg v)
    calc
      ‖E v B - E v A‖ ≤ ‖E v B‖ + ‖E v A‖ := norm_sub_le _ _
      _ = 2 := by norm_num [hEn]
  have hD (t : ℝ) :
      D t * conj (D t) = ∑ i, ∑ j, p i j * E (ξ i - ξ j) t := by
    simp only [D, map_sum, map_mul]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hprod]
    dsimp only [p]
    ring
  have hexpand :
      (∫ t in A..B, D t * conj (D t)) =
        ∑ i, ∑ j, p i j * K (ξ i - ξ j) := by
    have hc (i j : ι) : Continuous (fun t => p i j * E (ξ i - ξ j) t) :=
      continuous_const.mul (hEc _)
    have hs (i : ι) : Continuous (fun t => ∑ j, p i j * E (ξ i - ξ j) t) := by
      first
      | exact continuous_finsetSum _ fun j _ => hc i j
      | exact continuous_finset_sum _ fun j _ => hc i j
      | fun_prop
    simp_rw [hD]
    first | rw [intervalIntegral.integral_finsetSum] | rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      first | rw [intervalIntegral.integral_finsetSum] | rw [intervalIntegral.integral_finset_sum]
      · simp [K, intervalIntegral.integral_const_mul]
      · exact fun j _ => (hc i j).intervalIntegrable _ _
    · exact fun i _ => (hs i).intervalIntegrable _ _
  let q (i j : ι) : ℂ :=
    p i j * (K (ξ i - ξ j) - if i = j then ((B - A : ℝ) : ℂ) else 0)
  have herr :
      (∫ t in A..B, D t * conj (D t)) - ((B - A : ℝ) : ℂ) * (∑ i, p i i) =
        ∑ i, ∑ j, q i j := by
    rw [hexpand]
    simp [q, mul_sub, mul_ite, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  let w (i j : ι) : ℝ := |ξ i - ξ j|⁻¹
  have hw (i j : ι) : 0 ≤ w i j := inv_nonneg.mpr (abs_nonneg _)
  have hsym (i j : ι) : w i j = w j i :=
    congrArg (fun x : ℝ => x⁻¹) (abs_sub_comm (ξ i) (ξ j))
  have hpair (i j : ι) : ‖q i j‖ ≤ (‖a i‖ ^ 2 + ‖a j‖ ^ 2) * w i j := by
    by_cases hij : i = j
    · subst j
      simp [q, hK0, w]
    · have hv : ξ i - ξ j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hξ h))
      have huv : 2 * ‖a i‖ * ‖a j‖ ≤ ‖a i‖ ^ 2 + ‖a j‖ ^ 2 := by
        nlinarith [sq_nonneg (‖a i‖ - ‖a j‖)]
      simp only [q, if_neg hij, sub_zero, p, norm_mul, Complex.norm_conj]
      calc
        ‖a i‖ * ‖a j‖ * ‖K (ξ i - ξ j)‖ ≤
            ‖a i‖ * ‖a j‖ * (2 / |ξ i - ξ j|) :=
          mul_le_mul_of_nonneg_left (hK _ hv) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (2 * ‖a i‖ * ‖a j‖) * w i j := by dsimp [w]; rw [div_eq_mul_inv]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right huv (hw i j)
  have hrow : (∑ i, ∑ j, ‖a i‖ ^ 2 * w i j) ≤ (∑ i, ‖a i‖ ^ 2) * R := calc
    _ = ∑ i, ‖a i‖ ^ 2 * (∑ j, w i j) := by simp only [Finset.mul_sum]
    _ ≤ ∑ i, ‖a i‖ ^ 2 * R :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hR i) (sq_nonneg _)
    _ = _ := by rw [Finset.sum_mul]
  have hcol : (∑ i, ∑ j, ‖a j‖ ^ 2 * w i j) = ∑ i, ∑ j, ‖a i‖ ^ 2 * w i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i]
  rw [herr]
  calc
    ‖∑ i, ∑ j, q i j‖ ≤ ∑ i, ‖∑ j, q i j‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖q i j‖ := Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, (‖a i‖ ^ 2 + ‖a j‖ ^ 2) * w i j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ ≤ 2 * R * ∑ i, ‖a i‖ ^ 2 := by
      simp only [add_mul, Finset.sum_add_distrib, hcol]
      linarith only [hrow]
```
