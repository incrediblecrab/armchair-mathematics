```lean
noncomputable section PackedCoefficient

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

def pcCode {B r : ℕ} (d : Fin r → Fin B) : ℕ :=
  ∑ i, (d i).val * B ^ i.val

theorem pcCode_succ {B r : ℕ} (d : Fin (r + 1) → Fin B) :
    pcCode d = (d 0).val + pcCode (fun i : Fin r => d i.succ) * B := by
  unfold pcCode
  rw [Fin.sum_univ_succ]
  simp [pow_succ, ← mul_assoc, Finset.sum_mul]

theorem pcCode_inj {B r : ℕ} : Function.Injective (@pcCode B r) := by
  induction r with
  | zero =>
    intro d e _
    funext i
    exact Fin.elim0 i
  | succ r ih =>
    intro d e h
    rw [pcCode_succ d, pcCode_succ e] at h
    have hmod := congrArg (fun t : ℕ => t % B) h
    have hz : (d 0).val = (e 0).val := by
      simpa [Nat.add_mod, Nat.mod_eq_of_lt (d 0).isLt, Nat.mod_eq_of_lt (e 0).isLt]
        using hmod
    have hB : B ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt (d 0).isLt)
    rw [hz] at h
    have ht : (fun i : Fin r => d i.succ) = (fun i : Fin r => e i.succ) :=
      ih (mul_right_cancel₀ hB (Nat.add_left_cancel h))
    funext i
    exact Fin.cases (Fin.ext hz) (fun j => congrFun ht j) i

theorem pcCode_compl {B r : ℕ} (d : Fin r → Fin B) :
    pcCode d + pcCode (fun i => (d i).rev) + 1 = B ^ r := by
  induction r with
  | zero => simp [pcCode]
  | succ r ih =>
    rw [pcCode_succ d, pcCode_succ (fun i => (d i).rev), pow_succ]
    have ht := congrArg (fun t : ℕ => t * B) (ih (fun i => d i.succ))
    have h0 : (d 0).val + (d 0).rev.val + 1 = B := by
      have h := (d 0).isLt
      simp only [Fin.rev]
      omega
    simp only [Nat.add_mul, Nat.one_mul] at ht
    omega

def pcWeight (A : Type) [CommSemiring A] {B r : ℕ} (z : Fin r → Fin B) : A :=
  ∏ i, if (z i).val + 1 = B then 2 else 1

def pcMask (A : Type) [CommSemiring A] (B r : ℕ) : Polynomial A :=
  ∑ z : Fin r → Fin B, Polynomial.monomial (pcCode z) (pcWeight A z)

private theorem pcSumCoeff {A I : Type} [CommSemiring A] (s : Finset I)
    (p : I → Polynomial A) (n : ℕ) :
    (∑ i ∈ s, p i).coeff n = ∑ i ∈ s, (p i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih, Polynomial.coeff_add]

theorem pcCoeff {A : Type} [CommSemiring A] {B r : ℕ} (d : Fin r → Fin B) (a : A) :
    (Polynomial.monomial (pcCode d) a * pcMask A B r).coeff (B ^ r - 1) =
      a * pcWeight A (fun i => (d i).rev) := by
  classical
  have hc := pcCode_compl d
  simp only [pcMask, Finset.mul_sum, pcSumCoeff, Polynomial.monomial_mul_monomial,
    Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single (fun i => (d i).rev)]
  · have h : pcCode d + pcCode (fun i => (d i).rev) = B ^ r - 1 := by omega
    simp [h]
  · intro z _ hne
    have hz : pcCode z ≠ pcCode (fun i => (d i).rev) := fun he => hne (pcCode_inj he)
    have h : pcCode d + pcCode z ≠ B ^ r - 1 := by omega
    simp [h, Ne.symm h]
  · simp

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
  have hi := (d i).isLt
  have hh : (d i).rev.val + 1 = B ↔ (d i).val = 0 := by
    simp only [Fin.rev]
    omega
  by_cases h : (d i).val = 0 <;> simp [f, Fintype.sum_bool, hh, h, one_add_one_eq_two]

theorem pcTable {A I : Type} [CommSemiring A] {B r : ℕ} (s : Finset I)
    (d : I → Fin r → Fin B) (a : I → A) :
    ((∑ j ∈ s, Polynomial.monomial (pcCode (d j)) (a j)) * pcMask A B r).coeff
        (B ^ r - 1) =
      ∑ e : Fin r → Bool, ∑ j ∈ s, a j * ∏ i, (if e i then (1 : A) else 0) ^ (d j i).val := by
  classical
  rw [Finset.sum_mul, pcSumCoeff, Finset.sum_comm (s := Finset.univ) (t := s)]
  apply Finset.sum_congr rfl
  intro j _
  rw [pcCoeff, ← pcBoolWeight, Finset.mul_sum]

private theorem pcMonoProd {A I : Type} [CommSemiring A] (s : Finset I)
    (k : I → ℕ) (a : I → A) :
    (∏ i ∈ s, Polynomial.monomial (k i) (a i)) =
      Polynomial.monomial (∑ i ∈ s, k i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih, Polynomial.monomial_mul_monomial]

theorem pcMask_factor (A : Type) [CommSemiring A] (B r : ℕ) :
    pcMask A B r = ∏ i : Fin r, ∑ v : Fin B,
      Polynomial.monomial (v.val * B ^ i.val) (if v.val + 1 = B then (2 : A) else 1) := by
  classical
  rw [Fintype.prod_sum (fun (i : Fin r) (v : Fin B) =>
    Polynomial.monomial (v.val * B ^ i.val) (if v.val + 1 = B then (2 : A) else 1))]
  unfold pcMask
  exact Finset.sum_congr rfl fun z _ => (pcMonoProd _ _ _).symm

#check Polynomial.natDegree_sum_le
#check Polynomial.natDegree_mul_le
#check Polynomial.natDegree_monomial_le
#check MvPolynomial.eval₂_monomial
#check MvPolynomial.eval₂_eq
#check Finsupp.prod_fintype
#check Finset.sum_range_add
#check Fin.sum_univ_eq_sum_range
#check Polynomial.monomial_eq_C_mul_X
#check Polynomial.divX
#check Polynomial.contract

end PackedCoefficient
```
