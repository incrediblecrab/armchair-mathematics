```lean
private theorem marked_poly_gram_zero {m n : Type*} [Fintype m]
    (Z : Matrix m n (Polynomial ℝ)) (h : Z.transpose * Z = 0) : Z = 0 := by
  classical
  apply Matrix.ext
  intro i j
  change Z i j = 0
  apply Polynomial.funext
  intro t
  let ev : Polynomial ℝ →+* ℝ := Polynomial.evalRingHom t
  have hh := congrArg (fun M : Matrix n n (Polynomial ℝ) => ev (M j j)) h
  change ev (∑ k, Z k j * Z k j) = ev 0 at hh
  have hs : (∑ k, (ev (Z k j)) ^ 2) = 0 := by
    simpa only [map_sum, map_mul, map_zero, pow_two] using hh
  have hl : (ev (Z i j)) ^ 2 ≤ ∑ k, (ev (Z k j)) ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (ev (Z k j))) (Finset.mem_univ i)
  rw [hs] at hl
  change ev (Z i j) = ev 0
  rw [map_zero]
  simpa using le_antisymm hl (sq_nonneg _)

private theorem marked_poly_pow_kernel {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n (Polynomial ℝ)) (hA : A.IsSymm)
    (k : ℕ) (B : Matrix n n (Polynomial ℝ)) (h : A ^ k * B = 0) :
    A * B = 0 := by
  have step (E : Matrix n n (Polynomial ℝ)) (he : A * (A * E) = 0) : A * E = 0 := by
    apply marked_poly_gram_zero
    calc
      (A * E).transpose * (A * E) = E.transpose * (A * (A * E)) := by
        rw [Matrix.transpose_mul, show A.transpose = A from hA, mul_assoc]
      _ = 0 := by rw [he, mul_zero]
  induction k generalizing B with
  | zero =>
    have hb : B = 0 := by simpa using h
    simp [hb]
  | succ k ih =>
    apply step
    apply ih (A * B)
    simpa only [pow_succ, mul_assoc] using h

/-- For a singular symmetric polynomial matrix the separator can be constructed
from its characteristic polynomial, even when the generic nullity exceeds one.
After removing the maximal power of `X`, the required gap is precisely the
constant coefficient `D` of the remaining factor. -/
theorem marked_charpoly_gap_separator {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n (Polynomial ℝ)) (hA : A.IsSymm) (hz : A.det = 0)
    (k : ℕ) (D : Polynomial ℝ) (q : Polynomial (Polynomial ℝ)) (hD : D ≠ 0)
    (hchar : A.charpoly = Polynomial.X ^ k * (Polynomial.C D + q * Polynomial.X)) :
    ∃ S T : Matrix n n (Polynomial ℝ), S ≠ 0 ∧ S.IsSymm ∧ A * S = 0 ∧
      S = D • (1 : Matrix n n (Polynomial ℝ)) + T * A := by
  classical
  let S := Polynomial.aeval A (Polynomial.C D + q * Polynomial.X)
  let T := Polynomial.aeval A q
  have hsep : S = D • (1 : Matrix n n (Polynomial ℝ)) + T * A := by
    simp [S, T, Algebra.algebraMap_eq_smul_one]
  have hkill : A ^ k * S = 0 := by
    have hh := Matrix.aeval_self_charpoly A
    rw [hchar] at hh
    simpa only [S, map_mul, map_pow, Polynomial.aeval_X] using hh
  have hpow (d : ℕ) : (A ^ d).transpose = A ^ d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, Matrix.transpose_mul, ih, show A.transpose = A from hA]
      exact (pow_succ' A d).symm.trans (pow_succ A d)
  have heval (p : Polynomial (Polynomial ℝ)) : (Polynomial.aeval A p).IsSymm := by
    induction p using Polynomial.induction_on' with
    | add p r hp hr =>
      rw [map_add]
      exact hp.add hr
    | monomial d r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C,
        map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      change (r • A ^ d).transpose = r • A ^ d
      rw [Matrix.transpose_smul, hpow]
  refine ⟨S, T, ?_, heval _, marked_poly_pow_kernel A hA k S hkill, hsep⟩
  intro hzero
  have hneg : D • (1 : Matrix n n (Polynomial ℝ)) = -(T * A) :=
    eq_neg_of_add_eq_zero_left (hsep.symm.trans hzero)
  have hh := congrArg (fun M : Matrix n n (Polynomial ℝ) => M.det) hneg
  have hd : D ^ Fintype.card n = 0 := by
    simpa [Matrix.det_smul, Matrix.det_neg, Matrix.det_mul, hz] using hh
  exact (pow_ne_zero _ hD) hd
```
