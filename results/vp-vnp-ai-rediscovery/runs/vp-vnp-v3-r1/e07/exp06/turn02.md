```lean
noncomputable def satPacked {R : Type} [CommSemiring R] {n m : ℕ}
    (A B : Fin n → ℕ) (D : Fin m → ℕ) (z : Fin n → R) (q : Fin m → R) :
    Polynomial R :=
  (∏ i, (1 + Polynomial.monomial (A i) (z i))) *
  (∏ i, (1 + Polynomial.monomial (B i) (1 : R))) *
  (∏ j, (1 + Polynomial.monomial (D j) (1 : R)) *
    (1 + Polynomial.monomial (2 * D j) (1 : R)) *
    (1 + Polynomial.monomial (4 * D j) (q j)))

def satHigh {R : Type} [One R] (h : Fin 8) (q : R) : R :=
  if 4 ≤ h.val then q else 1

theorem satProdMonomial {I R : Type} [CommSemiring R] (t : Finset I)
    (E : I → ℕ) (w : I → R) :
    (∏ i ∈ t, Polynomial.monomial (E i) (w i)) =
      Polynomial.monomial (∑ i ∈ t, E i) (∏ i ∈ t, w i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Polynomial.monomial_zero_left]
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih,
      Polynomial.monomial_mul_monomial]

theorem satChoices {I J R : Type} [Fintype I] [Fintype J] [CommSemiring R]
    (E : I → J → ℕ) (w : I → J → R) :
    (∏ i, ∑ j, Polynomial.monomial (E i j) (w i j)) =
      ∑ x : I → J, Polynomial.monomial (∑ i, E i (x i)) (∏ i, w i (x i)) := by
  classical
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun x _ => satProdMonomial _ _ _

theorem satOneExpand {R : Type} [CommSemiring R] (d : ℕ) (w : R) :
    1 + Polynomial.monomial d w =
      ∑ b : Bool, Polynomial.monomial (if b then d else 0) (if b then w else 1) := by
  rw [Fintype.sum_bool]
  simp [Polynomial.monomial_zero_left, add_comm]

theorem satSlackExpand {R : Type} [CommSemiring R] (d : ℕ) (q : R) :
    (1 + Polynomial.monomial d (1 : R)) *
    (1 + Polynomial.monomial (2*d) (1 : R)) *
    (1 + Polynomial.monomial (4*d) q) =
      ∑ h : Fin 8, Polynomial.monomial (h.val*d) (satHigh h q) := by
  have h12 : d + 2*d = 3*d := by omega
  have h14 : d + 4*d = 5*d := by omega
  have h24 : 2*d + 4*d = 6*d := by omega
  have h34 : 3*d + 4*d = 7*d := by omega
  rw [Fin.sum_univ_eight]
  norm_num [satHigh, add_mul, mul_add, Polynomial.monomial_mul_monomial,
    Polynomial.monomial_zero_left, h12, h14, h24, h34] <;> ac_rfl

theorem satMulSums {I J R : Type} [Fintype I] [Fintype J] [CommSemiring R]
    (f : I → R) (g : J → R) :
    (∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, f i * g j := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

def satChosen {n : ℕ} (a : Fin n → Bool) (A : Fin n → ℕ) : ℕ :=
  ∑ i, if a i then A i else 0

def satTotal {n m : ℕ} (A B : Fin n → ℕ) (D : Fin m → ℕ)
    (a b : Fin n → Bool) (h : Fin m → Fin 8) : ℕ :=
  satChosen a A + satChosen b B + ∑ j, (h j).val * D j

theorem satPackedExpand {R : Type} [CommSemiring R] {n m : ℕ}
    (A B : Fin n → ℕ) (D : Fin m → ℕ) (z : Fin n → R) (q : Fin m → R) :
    satPacked A B D z q =
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, ∑ h : Fin m → Fin 8,
        Polynomial.monomial (satTotal A B D a b h)
          ((∏ i, if a i then z i else 1) * ∏ j, satHigh (h j) (q j)) := by
  classical
  unfold satPacked satTotal satChosen
  simp_rw [satSlackExpand, satOneExpand, satChoices]
  rw [satMulSums]
  simp only [Finset.sum_mul]
  simp [Finset.mul_sum, Polynomial.monomial_mul_monomial]

theorem satSumCoeff {I R : Type} [CommSemiring R] (t : Finset I)
    (f : I → Polynomial R) (k : ℕ) :
    (∑ i ∈ t, f i).coeff k = ∑ i ∈ t, (f i).coeff k := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp [hi, ih]

theorem satPackedCoeff {R : Type} [CommSemiring R] {n m : ℕ}
    (A B : Fin n → ℕ) (D : Fin m → ℕ) (z : Fin n → R) (q : Fin m → R) (k : ℕ) :
    (satPacked A B D z q).coeff k =
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, ∑ h : Fin m → Fin 8,
        if satTotal A B D a b h = k then
          (∏ i, if a i then z i else 1) * ∏ j, satHigh (h j) (q j)
        else 0 := by
  classical
  rw [satPackedExpand]
  simp only [satSumCoeff, Polynomial.coeff_monomial, Finsupp.single_apply]
```
