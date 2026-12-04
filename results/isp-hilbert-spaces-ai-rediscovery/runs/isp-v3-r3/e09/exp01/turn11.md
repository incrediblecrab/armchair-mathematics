```lean
abbrev MixedShiftL1 := ↥(lp (fun _ : ℕ => ℂ) 1)

noncomputable def mixedShiftAtom (j : ℕ) : MixedShiftL1 := lp.single 1 j (1 : ℂ)

def mixedShiftProduct (w : ℕ → ℂ) (b k : ℕ) : ℂ :=
  ∏ t ∈ Finset.range k, w (b + t)

theorem mixedShift_power_atom (A : MixedShiftL1 →L[ℂ] MixedShiftL1) (w : ℕ → ℂ)
    (hA : ∀ b, A (mixedShiftAtom b) = w b • mixedShiftAtom (b + 1)) (b k : ℕ) :
    (A ^ k) (mixedShiftAtom b) = mixedShiftProduct w b k • mixedShiftAtom (b + k) := by
  induction k with
  | zero => simp [mixedShiftProduct]
  | succ k ih =>
    rw [pow_succ' A k, ContinuousLinearMap.mul_apply, ih, map_smul, hA, smul_smul]
    simp only [mixedShiftProduct, Finset.prod_range_succ, Nat.add_assoc]

theorem mixedShift_polynomial_diagonal
    (A : MixedShiftL1 →L[ℂ] MixedShiftL1) (w : ℕ → ℂ)
    (hA : ∀ b, A (mixedShiftAtom b) = w b • mixedShiftAtom (b + 1))
    (p : Polynomial ℂ) (b k : ℕ) :
    ((Polynomial.aeval A p) (mixedShiftAtom b)) (b + k) =
      p.coeff k * mixedShiftProduct w b k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, add_mul, ← hp, ← hq]
    rfl
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    change a * (((A ^ n) (mixedShiftAtom b)) (b + k)) = _
    rw [mixedShift_power_atom A w hA]
    change a * (mixedShiftProduct w b n * (mixedShiftAtom (b + n)) (b + k)) = _
    by_cases h : n = k
    · subst n
      simp [mixedShiftAtom, lp.single_apply_self, Polynomial.coeff_monomial]
    · have hne : b + k ≠ b + n := by omega
      simp [mixedShiftAtom, lp.single_apply_ne 1 (b + n) (1 : ℂ) hne,
        Polynomial.coeff_monomial, h, Ne.symm h]

theorem mixedShift_summable_products_of_summable_rows
    (A : MixedShiftL1 →L[ℂ] MixedShiftL1) (w : ℕ → ℂ)
    (hA : ∀ b, A (mixedShiftAtom b) = w b • mixedShiftAtom (b + 1))
    (p : Polynomial ℂ) (k : ℕ) (hk : p.coeff k ≠ 0)
    (row : ℕ → MixedShiftL1 →L[ℂ] ℂ)
    (hrow : ∀ j (x : MixedShiftL1), row j x = ((Polynomial.aeval A p) x) j)
    (hs : Summable (fun j => ‖row j‖ ^ 2)) :
    Summable (fun b => ‖mixedShiftProduct w b k‖ ^ 2) := by
  have ht := (summable_nat_add_iff k).mpr hs
  have hc : Summable (fun b => ‖p.coeff k‖ ^ 2 * ‖mixedShiftProduct w b k‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) _ ht
    intro b
    rw [← mul_pow, ← norm_mul, ← mixedShift_polynomial_diagonal A w hA,
      ← hrow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hunit : ‖mixedShiftAtom b‖ = 1 := by
      simpa [mixedShiftAtom] using
        (lp.norm_single (E := fun _ : ℕ => ℂ) (p := 1) (by norm_num) b (1 : ℂ))
    simpa only [hunit, mul_one] using (row (b + k)).le_opNorm (mixedShiftAtom b)
  have hc0 : ‖p.coeff k‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hk)
  simpa only [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] using hc.mul_left (‖p.coeff k‖ ^ 2)⁻¹
```
