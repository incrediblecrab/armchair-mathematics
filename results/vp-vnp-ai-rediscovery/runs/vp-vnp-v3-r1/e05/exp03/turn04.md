```lean
noncomputable section PackingBridges

private def pcWeight (A : Type) [CommSemiring A] {B r : ℕ} (z : Fin r → Fin B) : A :=
  ∏ i, if (z i).val + 1 = B then 2 else 1

theorem pcBoolWeight {A : Type} [CommSemiring A] {B r : ℕ} (d : Fin r → Fin B) :
    (∑ e : Fin r → Bool, ∏ i, (if e i then (1 : A) else 0) ^ (d i).val) =
      pcWeight A (fun i => (d i).rev) := by
  classical
  let f (i : Fin r) (v : Bool) : A := (if v then (1 : A) else 0) ^ (d i).val
  change (∑ e : Fin r → Bool, ∏ i, f i (e i)) = _
  rw [← Fintype.prod_sum f]
  unfold pcWeight
  apply Finset.prod_congr rfl
  intro i _
  change (∑ v : Bool, f i v) = (if (d i).rev.val + 1 = B then 2 else 1)
  have hh : (d i).rev.val + 1 = B ↔ (d i).val = 0 := by
    have := (d i).isLt
    simp only [Fin.rev]
    omega
  rw [hh]
  by_cases h : (d i).val = 0 <;> simp [f, h, one_add_one_eq_two]

variable {R V A : Type} [CommSemiring R] [Fintype V] [CommSemiring A] {r : ℕ}

def pcFreePart (g : MvPolynomial (V ⊕ Fin r) R) (d : (V ⊕ Fin r) →₀ ℕ) :
    MvPolynomial V R := C (g.coeff d) * ∏ v, X v ^ d (.inl v)

theorem pcExpand (φ : MvPolynomial V R →+* A) (y : Fin r → A)
    (g : MvPolynomial (V ⊕ Fin r) R) :
    eval₂ (φ.comp C) (Sum.elim (fun v => φ (X v)) y) g =
      ∑ d ∈ g.support, φ (pcFreePart g d) * ∏ i, (y i) ^ d (.inr i) := by
  classical
  rw [MvPolynomial.eval₂_eq]
  apply Finset.sum_congr rfl
  intro d _
  let w := Sum.elim (fun v : V => φ (X v)) y
  change φ (C (g.coeff d)) * d.prod (fun i t => w i ^ t) = _
  rw [Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type]
  simp [w, pcFreePart, mul_assoc]

def pcPacked (B : ℕ) (g : MvPolynomial (V ⊕ Fin r) R) : Polynomial (MvPolynomial V R) :=
  eval₂ (Polynomial.C.comp C) (Sum.elim (fun v => Polynomial.C (X v))
    (fun i : Fin r => Polynomial.X ^ (B ^ i.val))) g

private theorem pcPowers {I : Type} (s : Finset I) (z : A) (u v : I → ℕ) :
    (∏ i ∈ s, (z ^ u i) ^ v i) = z ^ (∑ i ∈ s, v i * u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp [hi, ih, pow_add, Nat.mul_comm (v i) (u i), pow_mul]

theorem pcPacked_expand (B : ℕ) (g : MvPolynomial (V ⊕ Fin r) R) :
    pcPacked B g = ∑ d ∈ g.support,
      Polynomial.monomial (∑ i : Fin r, d (.inr i) * B ^ i.val) (pcFreePart g d) := by
  unfold pcPacked
  rw [pcExpand]
  apply Finset.sum_congr rfl
  intro d _
  rw [pcPowers Finset.univ Polynomial.X (fun i : Fin r => B ^ i.val) (fun i => d (.inr i))]
  exact Polynomial.C_mul_X_pow_eq_monomial _ _

theorem pcBits_expand (g : MvPolynomial (V ⊕ Fin r) R) (e : Fin r → Bool) :
    aeval (Sum.elim X fun i => if e i then 1 else 0) g =
      ∑ d ∈ g.support, pcFreePart g d *
        ∏ i, (if e i then (1 : MvPolynomial V R) else 0) ^ d (.inr i) := by
  exact pcExpand (RingHom.id _) (fun i => if e i then 1 else 0) g

theorem pcDyadic (z : A) (b : ℕ) :
    (∏ j ∈ Finset.range b, (1 + z ^ (2 ^ j))) =
      ∑ k ∈ Finset.range (2 ^ b), z ^ k := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.prod_range_succ, ih, pow_succ (2 : ℕ) b, Nat.mul_two, Finset.sum_range_add]
    simp [mul_add, Finset.sum_mul, pow_add, mul_comm]

private theorem pcLastWeight (z : A) (N : ℕ) :
    (∑ k ∈ Finset.range (N+1), (if k+1=N+1 then (2:A) else 1)*z^k) =
      (∑ k ∈ Finset.range (N+1), z^k) + z^N := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h : (∑ k ∈ Finset.range N, (if k+1=N+1 then (2:A) else 1)*z^k) =
      ∑ k ∈ Finset.range N, z^k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    simp [show k+1 ≠ N+1 by omega]
  rw [h]
  simp [two_mul, add_assoc]

theorem pcFastFactor (z : A) (b : ℕ) :
    (∑ v : Fin (2^b), (if v.val+1=2^b then (2:A) else 1)*z^v.val) =
      (∏ j ∈ Finset.range b, (1+z^(2^j))) + z^(2^b-1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (if k+1=2^b then (2:A) else 1)*z^k), pcDyadic]
  have hp : 0 < 2 ^ b := pow_pos (by decide) _
  generalize he : 2 ^ b = m at *
  cases m with
  | zero => omega
  | succ m => simpa using pcLastWeight z m

#check Polynomial.coeff_contract
#check Polynomial.coeff_divX
#check Polynomial.natDegree_le_iff_coeff_eq_zero
#check Polynomial.eq_C_of_natDegree_eq_zero
#check Polynomial.C_mul_X_pow_eq_monomial
#check MvPolynomial.le_totalDegree
#check MvPolynomial.degreeOf_le_totalDegree
#check MvPolynomial.le_degreeOf_of_mem_support

end PackingBridges
```
