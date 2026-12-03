```lean
private theorem divLift_sub_left (a b : Polynomial ℂ) (h : b.natDegree < a.natDegree) :
    (a - b).natDegree = a.natDegree := by
  rw [sub_eq_add_neg]
  apply Polynomial.natDegree_add_eq_left_of_natDegree_lt
  simpa using h

private theorem divLift_sub_right (a b : Polynomial ℂ) (h : a.natDegree < b.natDegree) :
    (a - b).natDegree = b.natDegree := by
  rw [sub_eq_add_neg, add_comm]
  have h' : a.natDegree < (-b).natDegree := by simpa using h
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h', Polynomial.natDegree_neg]

theorem divLift_section_degree (d : ℕ) (hd : 1 ≤ d) (x y : Polynomial ℂ)
    (h : x + (y + x ^ d) ^ 2 = Polynomial.X) :
    0 < x.natDegree ∧ y.natDegree = d * x.natDegree := by
  let w := y + x ^ d
  have hx : x = Polynomial.X - w ^ 2 := eq_sub_of_add_eq h
  have hy : y = w - x ^ d := by dsimp [w]; ring
  have hp (a : Polynomial ℂ) (k : ℕ) : (a ^ k).natDegree = k * a.natDegree := by
    simp [Polynomial.natDegree_pow, Nat.mul_comm]
  have hwx : w.natDegree < x.natDegree := by
    by_cases hw : w.natDegree = 0
    · have hlt : (w ^ 2).natDegree < (Polynomial.X : Polynomial ℂ).natDegree := by
        rw [hp, hw, Polynomial.natDegree_X]; decide
      rw [hx, divLift_sub_left _ _ hlt, Polynomial.natDegree_X, hw]
      decide
    · have hlt : (Polynomial.X : Polynomial ℂ).natDegree < (w ^ 2).natDegree := by
        rw [Polynomial.natDegree_X, hp]; omega
      rw [hx, divLift_sub_right _ _ hlt, hp]
      omega
  have hmul : x.natDegree ≤ d * x.natDegree := by
    simpa using Nat.mul_le_mul_right x.natDegree hd
  refine ⟨by omega, ?_⟩
  have hlt : w.natDegree < (x ^ d).natDegree := by
    rw [hp]
    exact lt_of_lt_of_le hwx hmul
  calc
    y.natDegree = (w - x ^ d).natDegree := congrArg _ hy
    _ = (x ^ d).natDegree := divLift_sub_right _ _ hlt
    _ = d * x.natDegree := hp _ _
```
