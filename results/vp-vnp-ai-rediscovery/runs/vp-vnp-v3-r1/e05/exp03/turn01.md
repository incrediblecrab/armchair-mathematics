```lean
section PackedCoefficient

private def packedS4 {A : Type} [CommSemiring A] (k : ℕ) : Polynomial A :=
  (Polynomial.monomial 0 1 + Polynomial.monomial k 1) *
    (Polynomial.monomial 0 1 + Polynomial.monomial (2 * k) 1) +
    Polynomial.monomial (3 * k) 1

theorem packed_four_example {A : Type} [CommSemiring A] (x : A) :
    ((Polynomial.monomial 6 x + Polynomial.monomial 1 1) *
      packedS4 1 * packedS4 4).coeff 15 = x + 2 := by
  simp only [packedS4, add_mul, mul_add, Polynomial.monomial_mul_monomial,
    Polynomial.coeff_add, Polynomial.coeff_monomial]
  norm_num <;> ring

def packedIndex {r : ℕ} (B : ℕ) (d : Fin r → ℕ) : ℕ :=
  ∑ i, d i * B ^ (i : ℕ)

theorem packedIndex_succ {r : ℕ} (B : ℕ) (d : Fin (r + 1) → ℕ) :
    packedIndex B d = d 0 + packedIndex B (fun i : Fin r => d i.succ) * B := by
  unfold packedIndex
  rw [Fin.sum_univ_succ]
  simp [pow_succ, ← mul_assoc, Finset.sum_mul]

theorem packedIndex_lt {r B : ℕ} (hB : 0 < B) (d : Fin r → ℕ)
    (hd : ∀ i, d i < B) : packedIndex B d < B ^ r := by
  induction r with
  | zero => simp [packedIndex]
  | succ r ih =>
    rw [packedIndex_succ, pow_succ]
    have ht := ih (fun i : Fin r => d i.succ) (fun i => hd i.succ)
    have hmul := Nat.mul_le_mul_right B (Nat.succ_le_of_lt ht)
    have h0 := hd 0
    rw [Nat.succ_mul] at hmul
    omega

end PackedCoefficient
```
