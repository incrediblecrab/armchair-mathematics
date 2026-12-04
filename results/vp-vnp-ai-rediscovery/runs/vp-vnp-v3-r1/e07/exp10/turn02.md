```lean
theorem pencil_counts (m b : ℕ) (c : Fin m → ℕ)
    (hw : b + (∑ i, c i * 2 ^ (i : ℕ)) + 1 = 2 ^ m)
    (hc : b + ∑ i, c i ≤ m) :
    b + ∑ i, c i = m ∧ (b = 0 → ∀ i, c i = 1) := by
  induction m generalizing b with
  | zero =>
    exact ⟨Nat.le_zero.mp hc, fun _ i => Fin.elim0 i⟩
  | succ m ih =>
    let t (i : Fin m) := c i.succ
    rw [Fin.sum_univ_succ] at hw hc ⊢
    have hw' : b + c 0 + (∑ i, t i * 2 ^ (i : ℕ)) * 2 + 1 = 2 ^ m * 2 := by
      simpa only [t, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
        ← Nat.mul_assoc, ← Finset.sum_mul, Nat.add_assoc] using hw
    change b + (c 0 + ∑ i, t i) ≤ m + 1 at hc
    let k := (b + c 0) / 2
    have hpar : b + c 0 = 2 * k + 1 := by dsimp [k]; omega
    have htw : k + (∑ i, t i * 2 ^ (i : ℕ)) + 1 = 2 ^ m := by omega
    have htc : k + ∑ i, t i ≤ m := by omega
    obtain ⟨heq, hall⟩ := ih k t htw htc
    have hk : k = 0 := by omega
    change b + (c 0 + ∑ i, t i) = m + 1 ∧ _
    refine ⟨by omega, fun hb i => ?_⟩
    exact Fin.cases (by omega : c 0 = 1) (fun j => hall hk j) i

theorem pencil_weight_iff (m : ℕ) (f : Fin m → Fin m) :
    (∑ i, 2 ^ (f i : ℕ)) = 2 ^ m - 1 ↔ Function.Bijective f := by
  classical
  let c (j : Fin m) : ℕ := ∑ i, if f i = j then 1 else 0
  have count_weight (w : Fin m → ℕ) :
      (∑ j, c j * w j) = ∑ i, w (f i) := by
    simp only [c, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  constructor
  · intro h
    have hpos : 0 < 2 ^ m := pow_pos (by decide) _
    have hw := count_weight (fun j => 2 ^ (j : ℕ))
    have hc : ∑ j, c j = m := by simpa using count_weight (fun _ => 1)
    have hall := (pencil_counts m 0 c (by simpa only [Nat.zero_add] using
      (show (∑ i, c i * 2 ^ (i : ℕ)) + 1 = 2 ^ m by omega))
      (by omega)).2 rfl
    have hs : Function.Surjective f := by
      intro j
      by_contra! hmiss
      have hz : c j = 0 := by simp [c, hmiss]
      have := hall j
      omega
    exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  · intro h
    rw [(Equiv.ofBijective f h).sum_comp (fun j => 2 ^ (j : ℕ))]
    rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ j)]
    simpa using Nat.geomSum_eq (m := 2) (by decide) m

#check Polynomial.finsetSum_coeff
#check Polynomial.coeff_monomial_ite
#check Polynomial.coeff_monomial_same
#check CharTwo.neg_eq
#check Finset.sum_bij'
#check Fintype.sum_subtype
#check Finset.sum_attach
#check Finset.sum_filter
#check Fintype.sum_equiv
```
