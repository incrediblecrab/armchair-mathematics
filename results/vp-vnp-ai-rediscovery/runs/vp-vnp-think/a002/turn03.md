```lean
-- Place this abbreviation before l09 when assembling the file. The proof
-- below checks its compatibility with `as_sum` without relying on l09 or l11.
private noncomputable abbrev coeff {V R : Type} [CommSemiring R]
    (d : V →₀ ℕ) (p : MvPolynomial V R) : R := by
  first
  | exact p.coeff d
  | exact MvPolynomial.coeff d p
  | exact p d
  | exact p.toFinsupp d

theorem sum_plugBits_zero_of_missing_witness {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2))
    (h : ∀ d ∈ p.support, ∃ i : Fin r, d (.inr i) = 0) :
    (∑ e : Fin r → Bool, plugBits e p) = 0 := by
  classical
  have expansion : p = ∑ d ∈ p.support, monomial d (coeff d p) := p.as_sum
  calc
    _ = ∑ e : Fin r → Bool, ∑ d ∈ p.support,
          plugBits e (monomial d (coeff d p)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← map_sum]
      exact congrArg (plugBits e) expansion
    _ = ∑ d ∈ p.support, ∑ e : Fin r → Bool,
          plugBits e (monomial d (coeff d p)) := Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      obtain ⟨i, hi⟩ := h d hd
      rw [sum_plugBits_monomial, if_neg (fun hall => hall i hi)]
```
