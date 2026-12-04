```lean
def transferPlane (a c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a - c, c * (2 * a - c); 1, -(a - c)]

theorem transferPlane_sq (a c : ℂ) :
    transferPlane a c ^ 2 = algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (a ^ 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transferPlane, pow_two, Matrix.mul_apply, Fin.sum_univ_two,
      Algebra.algebraMap_eq_smul_one] <;> ring

-- The correction is a single polynomial in a, independent of the coupling c.
theorem transferPlane_polynomial_corners (p : Polynomial ℂ) :
    ∃ v : Polynomial ℂ, ∀ a c : ℂ,
      (Polynomial.aeval (transferPlane a c) p) 0 0 = p.eval a - c * v.eval a ∧
      (Polynomial.aeval (transferPlane a c) p) 1 0 = v.eval a := by
  let M := Matrix (Fin 2) (Fin 2) ℂ
  let good (p : Polynomial ℂ) : Prop :=
    ∃ u v : Polynomial ℂ, p = u + Polynomial.X * v ∧ ∀ a c : ℂ,
      Polynomial.aeval (transferPlane a c) p =
        algebraMap ℂ M (u.eval a) + algebraMap ℂ M (v.eval a) * transferPlane a c
  have constGood (s : ℂ) : good (Polynomial.C s) := by
    refine ⟨Polynomial.C s, 0, by simp, fun a c => ?_⟩
    simp
  have addGood (p q : Polynomial ℂ) (hp : good p) (hq : good q) : good (p + q) := by
    obtain ⟨u, v, huv, hp'⟩ := hp
    obtain ⟨r, s, hrs, hq'⟩ := hq
    refine ⟨u + r, v + s, by rw [huv, hrs]; ring, fun a c => ?_⟩
    rw [map_add, hp', hq', Polynomial.eval_add, Polynomial.eval_add,
      map_add, map_add, add_mul]
    abel
  have step (p : Polynomial ℂ) (hp : good p) : good (p * Polynomial.X) := by
    obtain ⟨u, v, huv, hp'⟩ := hp
    refine ⟨v * Polynomial.X ^ 2, u, by rw [huv]; ring, fun a c => ?_⟩
    rw [map_mul, Polynomial.aeval_X, hp', add_mul, mul_assoc, ← pow_two,
      transferPlane_sq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, map_mul]
    exact add_comm _ _
  have allGood (q : Polynomial ℂ) : good q := by
    induction q using Polynomial.induction_on' with
    | add f g hf hg => exact addGood f g hf hg
    | monomial n s =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      induction n with
      | zero => simpa using constGood s
      | succ n ih => simpa only [pow_succ, ← mul_assoc] using step _ ih
  obtain ⟨u, v, huv, hp⟩ := allGood p
  refine ⟨v, fun a c => ?_⟩
  have he : p.eval a = u.eval a + a * v.eval a := by
    rw [huv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  rw [hp, he]
  change
    (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (u.eval a) +
      algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (v.eval a) * transferPlane a c) 0 0 = _ ∧
    (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (u.eval a) +
      algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (v.eval a) * transferPlane a c) 1 0 = _
  simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_apply, Fin.sum_univ_two, transferPlane]
  <;> ring

theorem repeated_scale_amplification (m k : ℕ) (hk : m + 1 ≤ k) :
    (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ k * (((k : ℝ) + 1)⁻¹) ^ m := by
  let x : ℝ := (k : ℝ) + 1
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hp : x ≠ 0 := (zero_lt_one.trans_le hx).ne'
  change x ≤ x ^ k * x⁻¹ ^ m
  have he : k = (k - m - 1 + 1) + m := by omega
  conv_rhs => lhs; rw [he, pow_add]
  rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp), mul_one, pow_succ]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (one_le_pow₀ hx (n := k - m - 1)) (zero_le_one.trans hx)
```
