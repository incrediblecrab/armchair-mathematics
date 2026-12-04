```lean
open MvPolynomial

/-- In characteristic `k+1`, the coefficient at `(k+1)m - 1` annihilates
all polynomial divergences. The hypothesis on `F^k` is supplied by
`exposed_power_coeff` when `m` is strictly exposed. -/
theorem exposed_coeff_not_divergence {ι K : Type*} [Fintype ι] [Field K]
    (k : ℕ) [CharP K (k + 1)] (F : MvPolynomial ι K) (m u : ι →₀ ℕ)
    (hu : ∀ i, u i + 1 = m i) (hc : (F^k).coeff (k • m) ≠ 0) :
    ¬ ∃ G : ι → MvPolynomial ι K,
      monomial u 1 * F^k = ∑ i, pderiv i (G i) := by
  classical
  let v := u + k • m
  have hv (i : ι) : v i + 1 = (k + 1) * m i := by
    simp only [v, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
    calc
      u i + k * m i + 1 = k * m i + (u i + 1) := by omega
      _ = (k + 1) * m i := by rw [hu i, Nat.add_mul, Nat.one_mul]
  have hz (i : ι) : (v i : K) + 1 = 0 := calc
    (v i : K) + 1 = ((v i + 1 : ℕ) : K) := by simp
    _ = (((k + 1) * m i : ℕ) : K) := by rw [hv i]
    _ = 0 := by rw [Nat.cast_mul, CharP.cast_eq_zero K (k + 1), zero_mul]
  rintro ⟨G, hG⟩
  have he := congrArg (fun f : MvPolynomial ι K => f.coeff v) hG
  change (monomial u 1 * F^k).coeff (u + k • m) =
    (∑ i, pderiv i (G i)).coeff v at he
  rw [MvPolynomial.coeff_monomial_mul, one_mul, MvPolynomial.coeff_sum] at he
  apply hc
  exact he.trans (Finset.sum_eq_zero fun i _ => by
    rw [MvPolynomial.coeff_pderiv, hz i, mul_zero])

/-- Obstruction after clearing a common pole of order `r` in a putative
primitive of `x^u dx₁⋯dxₙ / F`. The characteristic is larger than `r`. -/
theorem exposed_coeff_no_rational_primitive {ι K : Type*} [Fintype ι] [Field K]
    (r l : ℕ) [CharP K (r + l + 1)] (F : MvPolynomial ι K) (m u : ι →₀ ℕ)
    (hu : ∀ i, u i + 1 = m i)
    (hc : (F^(r+l)).coeff ((r+l) • m) ≠ 0) :
    ¬ ∃ G : ι → MvPolynomial ι K, monomial u 1 * F^r =
      ∑ i, (F * pderiv i (G i) - (r : MvPolynomial ι K) * G i * pderiv i F) := by
  classical
  let R := MvPolynomial ι K
  have hneg : ((l + 1 : ℕ) : R) = -(r : R) := by
    have h : (r : R) + ((l + 1 : ℕ) : R) = 0 := by
      rw [← Nat.cast_add, ← Nat.add_assoc]
      exact CharP.cast_eq_zero R (r + l + 1)
    linear_combination h
  have hp (i : ι) (d : ℕ) : pderiv i (F^(d+1)) =
      ((d+1 : ℕ) : R) * F^d * pderiv i F := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ F (d+1), Derivation.leibniz, ih]
      simp only [smul_eq_mul, Nat.cast_succ, pow_succ]
      ring
  rintro ⟨G, hG⟩
  apply exposed_coeff_not_divergence (r+l) F m u hu hc
  refine ⟨fun i => G i * F^(l+1), ?_⟩
  calc
    monomial u 1 * F^(r+l) = (monomial u 1 * F^r) * F^l := by rw [pow_add, mul_assoc]
    _ = _ := by
      rw [hG, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Derivation.leibniz, hp i l, hneg]
      simp only [smul_eq_mul, pow_succ]
      ring
```
