```lean
open scoped Polynomial

noncomputable def padeClear {K : Type*} [Field K] (m : ℕ)
    (h : ℕ → K[X]) (P Q : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (m + 1), h i * P ^ i * Q ^ (m - i)

theorem padeClear_natDegree {K : Type*} [Field K] (A B m : ℕ)
    (h : ℕ → K[X]) (P Q : K[X])
    (hh : ∀ i ≤ m, (h i).natDegree ≤ A)
    (hp : P.natDegree ≤ B) (hq : Q.natDegree ≤ B) :
    (padeClear m h P Q).natDegree ≤ A + B * m := by
  classical
  have term (i : ℕ) (hi : i ≤ m) :
      (h i * P ^ i * Q ^ (m - i)).natDegree ≤ A + B * m := by
    have hs : i + (m - i) = m := by omega
    calc
      _ ≤ (h i * P ^ i).natDegree + (Q ^ (m - i)).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ (h i).natDegree + (P ^ i).natDegree + (Q ^ (m - i)).natDegree :=
        Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ = (h i).natDegree + i * P.natDegree + (m - i) * Q.natDegree := by
        simp only [Polynomial.natDegree_pow, Nat.mul_comm]
      _ ≤ A + i * B + (m - i) * B :=
        Nat.add_le_add (Nat.add_le_add (hh i hi) (Nat.mul_le_mul_left i hp))
          (Nat.mul_le_mul_left (m - i) hq)
      _ = A + B * m := by
        rw [Nat.add_assoc, ← Nat.add_mul, hs, Nat.mul_comm m B]
  have sums (s : Finset ℕ) (hs : ∀ i ∈ s, i ≤ m) :
      (∑ i ∈ s, h i * P ^ i * Q ^ (m - i)).natDegree ≤ A + B * m := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact Polynomial.natDegree_add_le.trans
        (max_le (term i (hs i (Finset.mem_insert_self _ _)))
          (ih fun j hj => hs j (Finset.mem_insert_of_mem hj)))
  exact sums _ (fun i hi => by
    have := Finset.mem_range.mp hi
    omega)

theorem padeClear_exact_of_bezout_contact {K : Type*} [Field K] (B d : ℕ)
    (h : ℕ → K[X]) (P Q : K[X])
    (hh : ∀ i ≤ B * d, (h i).natDegree ≤ B)
    (hp : P.natDegree ≤ B) (hq : Q.natDegree ≤ B)
    (hc : (Polynomial.X : K[X]) ^ (B * (B * d + 1) + 1) ∣
      padeClear (B * d) h P Q) :
    padeClear (B * d) h P Q = 0 := by
  by_contra hn
  have hhi := Polynomial.natDegree_le_of_dvd hc hn
  have hlo := padeClear_natDegree B B (B * d) h P Q hh hp hq
  have hx : ((Polynomial.X : K[X]) ^ (B * (B * d + 1) + 1)).natDegree =
      B * (B * d + 1) + 1 := by simp
  rw [hx] at hhi
  have he : B * (B * d + 1) = B + B * (B * d) := by ring
  omega
```
