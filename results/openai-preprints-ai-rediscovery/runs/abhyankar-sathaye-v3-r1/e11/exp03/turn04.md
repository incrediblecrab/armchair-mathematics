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
        simp only [Polynomial.natDegree_pow]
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
      exact (Polynomial.natDegree_add_le _ _).trans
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

theorem padeClear_dvd_of_jet {K : Type*} [Field K] (m : ℕ)
    (h : ℕ → K[X]) (P Q J D : K[X])
    (hmatch : D ∣ P - Q * J)
    (hrel : D ∣ ∑ i ∈ Finset.range (m + 1), h i * J ^ i) :
    D ∣ padeClear m h P Q := by
  classical
  let π := Ideal.Quotient.mk (Ideal.span {D})
  have ker (p : K[X]) : π p = 0 ↔ D ∣ p :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hP := (ker _).mpr hmatch
  rw [map_sub, map_mul, sub_eq_zero] at hP
  apply (ker _).mp
  calc
    π (padeClear m h P Q) =
        ∑ i ∈ Finset.range (m + 1), π (h i) * π J ^ i * π Q ^ m := by
      unfold padeClear
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hs : i + (m - i) = m := by omega
      simp only [map_mul, map_pow, hP, mul_pow]
      calc
        π (h i) * (π Q ^ i * π J ^ i) * π Q ^ (m - i) =
            π (h i) * π J ^ i * (π Q ^ i * π Q ^ (m - i)) := by ring
        _ = _ := by rw [← pow_add, hs]
    _ = π (∑ i ∈ Finset.range (m + 1), h i * J ^ i) * π Q ^ m := by
      rw [map_sum, Finset.sum_mul]
      simp only [map_mul, map_pow]
    _ = 0 := by rw [(ker _).mpr hrel, zero_mul]

theorem pade_exact_of_bounded_jet {K : Type*} [Field K] (B d : ℕ)
    (h : ℕ → K[X]) (P Q J : K[X])
    (hh : ∀ i ≤ B * d, (h i).natDegree ≤ B)
    (hp : P.natDegree ≤ B) (hq : Q.natDegree ≤ B)
    (hmatch : (Polynomial.X : K[X]) ^ (B * (B * d + 1) + 1) ∣ P - Q * J)
    (hrel : (Polynomial.X : K[X]) ^ (B * (B * d + 1) + 1) ∣
      ∑ i ∈ Finset.range (B * d + 1), h i * J ^ i) :
    padeClear (B * d) h P Q = 0 :=
  padeClear_exact_of_bezout_contact B d h P Q hh hp hq
    (padeClear_dvd_of_jet (B * d) h P Q J _ hmatch hrel)

open Polynomial in
theorem pade_no_rational_inverse_of_degree {K : Type*} [Field K]
    (v : K[X]) (hv : 2 ≤ v.natDegree) :
    ¬ ∃ P Q : K[X], Q.comp v ≠ 0 ∧ P.comp v = X * Q.comp v := by
  rintro ⟨P, Q, hq, he⟩
  have hd := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_mul Polynomial.X_ne_zero hq,
    Polynomial.natDegree_X, Polynomial.natDegree_comp] at hd
  by_cases hh : P.natDegree ≤ Q.natDegree
  · have := Nat.mul_le_mul_right v.natDegree hh
    omega
  · have hh' := Nat.mul_le_mul_right v.natDegree
      (show Q.natDegree + 1 ≤ P.natDegree by omega)
    rw [Nat.add_mul, Nat.one_mul] at hh'
    omega

open Polynomial in
theorem pade_quadratic_inverse_iff {K : Type*} [Field K] (l c : K) (hl : l ≠ 0) :
    (∃ P Q : K[X], Q.comp (C c * X ^ 2 + C l * X) ≠ 0 ∧
      P.comp (C c * X ^ 2 + C l * X) = X * Q.comp (C c * X ^ 2 + C l * X)) ↔ c = 0 := by
  constructor
  · intro h
    by_contra hc
    apply (pade_no_rational_inverse_of_degree _ ?_) h
    have h₂ : (C c * X ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hc)
        (pow_ne_zero 2 Polynomial.X_ne_zero)]
      simp
    have h₁ : (C l * X).natDegree = 1 := by
      rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hl) Polynomial.X_ne_zero]
      simp
    have hd := Polynomial.natDegree_sub_le (C c * X ^ 2 + C l * X) (C l * X)
    rw [add_sub_cancel_right, h₂, h₁] at hd
    omega
  · rintro rfl
    refine ⟨X, C l, ?_, ?_⟩
    · rw [Polynomial.C_comp]
      exact Polynomial.C_ne_zero.mpr hl
    · simpa only [map_zero, zero_mul, zero_add, Polynomial.X_comp, Polynomial.C_comp]
        using (mul_comm (C l : K[X]) X)
```
