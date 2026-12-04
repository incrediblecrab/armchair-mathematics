```lean
namespace BudgetQE

theorem intCast_eq_zero_iff_abs {R : Type} [Ring R] (p : ℕ) [CharP R p] (z : ℤ) :
    (z : R) = 0 ↔ p ∣ z.natAbs := by
  cases z with
  | ofNat n => simpa using CharP.cast_eq_zero_iff R p n
  | negSucc n =>
    calc
      ((Int.negSucc n : ℤ) : R) = 0 ↔ -((n : R) + 1) = 0 := by
        rw [Int.cast_negSucc]
      _ ↔ ((n : R) + 1) = 0 := neg_eq_zero
      _ ↔ p ∣ (Int.negSucc n).natAbs := by
        simpa [Nat.cast_succ] using CharP.cast_eq_zero_iff R p (n + 1)

abbrev Params (n : ℕ) := MvPolynomial (Fin n) ℤ

noncomputable def assign {F : Type} [Field F] {n : ℕ} (a : Fin n → F) :
    Params n →+* F := MvPolynomial.eval₂Hom (Int.castRingHom F) a

-- Equality can be tested using only the two *unspecialized* finite supports.
theorem specialized_eq_iff {V F A B : Type} [CommSemiring A] [CommSemiring B]
    [CommSemiring F] (u : A →+* F) (v : B →+* F)
    (p : MvPolynomial V A) (q : MvPolynomial V B) :
    MvPolynomial.map u p = MvPolynomial.map v q ↔
      ∀ d ∈ p.support ∪ q.support, u (p.coeff d) = v (q.coeff d) := by
  classical
  constructor
  · intro h d _
    simpa using congrArg (fun t : MvPolynomial V F => t.coeff d) h
  · intro h
    ext d
    by_cases hd : d ∈ p.support ∪ q.support
    · simpa using h d hd
    · have hp : d ∉ p.support := fun hc => hd (Finset.mem_union_left _ hc)
      have hq : d ∉ q.support := fun hc => hd (Finset.mem_union_right _ hc)
      simp [MvPolynomial.notMem_support_iff.mp hp, MvPolynomial.notMem_support_iff.mp hq]

-- A specialization may *lower* degree. Test the high coefficients, not the
-- degree of the unspecialized template.
theorem specialized_degree_iff {V A F : Type} [CommSemiring A] [CommSemiring F]
    (u : A →+* F) (p : MvPolynomial V A) (m : ℕ) :
    (MvPolynomial.map u p).totalDegree ≤ m ↔
      ∀ d ∈ p.support, m < d.sum (fun _ n => n) → u (p.coeff d) = 0 := by
  classical
  constructor
  · intro h d _ hhi
    by_contra hn
    have hd : d ∈ (MvPolynomial.map u p).support := by
      simpa [MvPolynomial.mem_support_iff] using hn
    exact (Nat.not_le_of_lt hhi) ((MvPolynomial.le_totalDegree hd).trans h)
  · intro h
    apply Finset.sup_le
    intro d hd
    by_contra! hhi
    have hne := MvPolynomial.mem_support_iff.mp hd
    have hn : u (p.coeff d) ≠ 0 := by simpa using hne
    have horig : d ∈ p.support := MvPolynomial.mem_support_iff.mpr (fun hz => by
      simp [hz] at hn)
    exact hn (h d horig hhi)

noncomputable def bitSum {V A : Type} [CommSemiring A] {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) A) : MvPolynomial V A :=
  ∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) p

theorem map_bitSum {V A F : Type} [CommSemiring A] [CommSemiring F]
    (u : A →+* F) {r : ℕ} (p : MvPolynomial (V ⊕ Fin r) A) :
    MvPolynomial.map u (bitSum p) = bitSum (MvPolynomial.map u p) := by
  classical
  unfold bitSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl v => simp [hp]
    | inr j => cases he : e j <;> simp [hp, he]

end BudgetQE
```
