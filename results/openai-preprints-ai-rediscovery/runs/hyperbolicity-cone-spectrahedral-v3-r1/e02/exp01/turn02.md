```lean
theorem split_sq_sum {ι : Type} [Fintype ι] (a : ι → ℝ) {m : ℝ}
    (hm : 0 < m) (hn : (Fintype.card ι : ℝ) ≤ m) :
    (∑ i, a i) ^ 2 ≤ m * ∑ i, (a i) ^ 2 := by
  classical
  let u := (∑ i, a i) / m
  have hu : u * m = ∑ i, a i := div_mul_cancel₀ _ hm.ne'
  have hv : 0 ≤ ∑ i, ((a i) ^ 2 - a i * (2 * u) + u ^ 2) :=
    Finset.sum_nonneg fun i _ => by nlinarith only [sq_nonneg (a i - u)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hu] at hv
  have hv' : u ^ 2 * m ≤ ∑ i, (a i) ^ 2 := by
    nlinarith only [hv, mul_le_mul_of_nonneg_right hn (sq_nonneg u)]
  calc
    _ = (u * m) ^ 2 := by rw [hu]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hv' hm.le]

theorem split_normSq_sum {ι : Type} [Fintype ι] (b : ι → ℂ) {m : ℝ}
    (hm : 0 < m) (hn : (Fintype.card ι : ℝ) ≤ m) :
    Complex.normSq (∑ i, b i) ≤ m * ∑ i, Complex.normSq (b i) := by
  classical
  have hr : (∑ i, b i).re = ∑ i, (b i).re := by simp
  have hi : (∑ i, b i).im = ∑ i, (b i).im := by simp
  rw [Complex.normSq_apply, hr, hi]
  simp only [Complex.normSq_apply, ← sq, Finset.sum_add_distrib, mul_add]
  exact add_le_add (split_sq_sum (fun i => (b i).re) hm hn)
    (split_sq_sum (fun i => (b i).im) hm hn)

theorem split_reciprocal_bound (z a : ℂ) (ha : a.im ≤ 0) :
    z.im * Complex.normSq (z - a)⁻¹ ≤ -((z - a)⁻¹).im := by
  have h : z.im ≤ (z - a).im := by rw [Complex.sub_im]; linarith
  have hh := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (Complex.normSq_nonneg (z - a)))
  simpa [Complex.inv_im, Complex.normSq_inv, div_eq_mul_inv, ← neg_mul] using hh

theorem split_log_sum_ne {ι : Type} [Fintype ι] (a : ι → ℂ)
    (ha : ∀ i, (a i).im ≤ 0) {m : ℝ} (hm : 0 < m)
    (hn : (Fintype.card ι : ℝ) ≤ m) (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im) :
    (m : ℂ) + (w - z) * (∑ i, (z - a i)⁻¹) ≠ 0 := by
  classical
  let b := fun i => (z - a i)⁻¹
  let S := ∑ i, b i
  change (m : ℂ) + (w - z) * S ≠ 0
  have hsum : z.im * ∑ i, Complex.normSq (b i) ≤ -S.im := by
    simp only [S, Complex.im_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => split_reciprocal_bound z (a i) (ha i)
  have hbound : z.im * Complex.normSq S ≤ m * -S.im := by
    nlinarith only [mul_le_mul_of_nonneg_left (split_normSq_sum b hm hn) hz.le,
      mul_le_mul_of_nonneg_left hsum hm.le]
  intro he
  by_cases hS : S = 0
  · simpa [hS, hm.ne'] using he
  have hsolve : w = z - (m : ℂ) / S := by
    field_simp [hS]
    linear_combination he
  have hle := (le_div_iff₀ (Complex.normSq_pos.mpr hS)).2 hbound
  rw [hsolve, Complex.sub_im] at hw
  have hd : ((m : ℂ) / S).im = m * -S.im / Complex.normSq S := by
    simp [div_eq_mul_inv, Complex.inv_im, mul_assoc]
  rw [hd] at hw
  linarith

#check Polynomial.eq_prod_roots_of_splits
#check Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
#check Polynomial.Splits.eval_derivative
#check IsAlgClosed.splits
#check Polynomial.Splits.eq_prod_roots
#check Polynomial.Splits.natDegree_eq_card_roots
#check Multiset.prod_map_get
#check Fin.prod_ofFn
#check List.prod_ofFn
#check List.ofFn_get
#check Polynomial.derivative_prod
#check Polynomial.eval_prod
#check Polynomial.mem_roots
```
