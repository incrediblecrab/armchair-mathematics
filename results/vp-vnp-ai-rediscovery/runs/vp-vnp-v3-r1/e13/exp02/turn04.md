```lean
namespace BoolML

noncomputable section

variable {R V W : Type} {r : ℕ}

def diag [CommSemiring R] :
    MvPolynomial (V ⊕ W) R →ₐ[R] Polynomial (MvPolynomial V R) :=
  aeval (Sum.elim (fun v => Polynomial.C (X v)) (fun _ => Polynomial.X))

@[simp] theorem diag_C [CommSemiring R] (c : R) :
    diag (V := V) (W := W) (C c) = Polynomial.C (C c) := by
  rw [diag, aeval_C]
  rfl

@[simp] theorem diag_X_right [CommSemiring R] (w : W) :
    diag (R := R) (V := V) (X (.inr w)) = Polynomial.X := by simp [diag]

@[simp] theorem diag_lift [CommSemiring R] (p : MvPolynomial V R) :
    diag (rename (Sum.inl : V → V ⊕ W) p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on <;> simp_all [diag]

def factor [CommRing R] (b : Bool) (i : Fin r) : MvPolynomial (V ⊕ Fin r) R :=
  if b then X (.inr i) else 1 - X (.inr i)

def table [CommRing R] (f : (Fin r → Bool) → MvPolynomial V R) :
    MvPolynomial (V ⊕ Fin r) R :=
  ∑ e, rename Sum.inl (f e) * ∏ i, factor (e i) i

def bitEval [CommSemiring R] (w : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) R →ₐ[R] MvPolynomial V R :=
  aeval (Sum.elim X fun i => if w i then 1 else 0)

@[simp] theorem bitEval_lift [CommSemiring R] (w : Fin r → Bool) (p : MvPolynomial V R) :
    bitEval w (rename Sum.inl p) = p := by
  induction p using MvPolynomial.induction_on <;> simp_all [bitEval]

theorem bitEval_factor [CommRing R] (w : Fin r → Bool) (b : Bool) (i : Fin r) :
    bitEval (R := R) (V := V) w (factor b i) = if b = w i then 1 else 0 := by
  cases b <;> cases h : w i <;> simp [factor, bitEval, h]

theorem bitEval_table [CommRing R] (f : (Fin r → Bool) → MvPolynomial V R)
    (w : Fin r → Bool) : bitEval w (table f) = f w := by
  classical
  rw [table, map_sum, Finset.sum_eq_single w]
  · simp [map_prod, bitEval_factor]
  · intro e _ he
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ w i := Function.ne_iff.mp he
    rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [bitEval_factor, if_neg hi]), mul_zero]
  · simp

def point [CommSemiring R] (t : R) : MvPolynomial (V ⊕ W) R →ₐ[R] MvPolynomial V R :=
  aeval (Sum.elim X fun _ => C t)

@[simp] theorem point_lift [CommSemiring R] (t : R) (p : MvPolynomial V R) :
    point t (rename (Sum.inl : V → V ⊕ W) p) = p := by
  induction p using MvPolynomial.induction_on <;> simp_all [point]

theorem midpoint_factor [CommRing R] {t : R} (ht : 2*t = 1) (b : Bool) (i : Fin r) :
    point (V := V) t (factor b i) = C t := by
  have he : 1-t = t := by linear_combination -ht
  cases b
  · simpa [factor, point] using congrArg (C : R →+* MvPolynomial V R) he
  · simp [factor, point]

theorem midpoint_sum [CommRing R] {t : R} (ht : 2*t = 1)
    (f : (Fin r → Bool) → MvPolynomial V R) :
    point t (table f) * C (2 : R)^r = ∑ e, f e := by
  classical
  rw [table, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  simp only [map_mul, point_lift, map_prod, midpoint_factor ht, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [mul_assoc, ← mul_pow, ← map_mul, mul_comm t (2 : R), ht, map_one, one_pow, mul_one]

theorem coeff_prod_linear {A I : Type} [CommRing A] [IsDomain A]
    (s : Finset I) (a : I → A) :
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (a i))).coeff s.card = 1 := by
  classical
  let p (u : Finset I) : Polynomial A := ∏ i ∈ u, (Polynomial.X + Polynomial.C (a i))
  have hm (u : Finset I) : (p u).Monic := by
    apply Polynomial.monic_prod_of_monic
    intro i _
    exact Polynomial.monic_X_add_C _
  have hd (u : Finset I) : (p u).natDegree = u.card := by
    induction u using Finset.induction_on with
    | empty => simp [p]
    | @insert i u hi ih =>
      rw [show p (insert i u) = (Polynomial.X + Polynomial.C (a i)) * p u by simp [p, hi],
        Polynomial.natDegree_mul (Polynomial.monic_X_add_C _).ne_zero (hm u).ne_zero,
        Polynomial.natDegree_X_add_C, ih, Finset.card_insert_of_notMem hi, Nat.add_comm]
  change (p s).coeff s.card = 1
  rw [← hd s]
  exact hm s

theorem charTwo_diag_factor [CommRing R] [CharP R 2] (b : Bool) (i : Fin r) :
    diag (V := V) (R := R) (factor b i) =
      Polynomial.X + Polynomial.C (if b then (0 : MvPolynomial V R) else 1) := by
  cases b
  · simp only [factor, Bool.false_eq_true, ↓reduceIte, map_sub, map_one, diag_X_right]
    have h := CharTwo.add_self_eq_zero (Polynomial.X : Polynomial (MvPolynomial V R))
    linear_combination -h
  · simp [factor]

theorem coeff_sum {A I : Type} [Semiring A] (s : Finset I) (p : I → Polynomial A) (k : ℕ) :
    (∑ i ∈ s, p i).coeff k = ∑ i ∈ s, (p i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih, Polynomial.coeff_add]

theorem charTwo_top_sum [Field R] [CharP R 2] (f : (Fin r → Bool) → MvPolynomial V R) :
    (diag (table f)).coeff r = ∑ e, f e := by
  classical
  simp only [table, map_sum, map_mul, diag_lift, map_prod, charTwo_diag_factor,
    coeff_sum, Polynomial.coeff_C_mul]
  apply Finset.sum_congr rfl
  intro e _
  have h := coeff_prod_linear (A := MvPolynomial V R) (Finset.univ : Finset (Fin r))
    (fun i => if e i then 0 else 1)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  rw [h, mul_one]

def oldVar : V ⊕ Fin r → (V ⊕ Fin r) ⊕ Fin r :=
  Sum.elim (fun v => .inl (.inl v)) Sum.inr

def kernel [CommRing R] (i : Fin r) : MvPolynomial ((V ⊕ Fin r) ⊕ Fin r) R :=
  let y := X (Sum.inr i)
  let z := X (Sum.inl (Sum.inr i))
  (1-y)*(1-z) + y*z

def tableVerifier [CommRing R] (q : MvPolynomial (V ⊕ Fin r) R) :
    MvPolynomial ((V ⊕ Fin r) ⊕ Fin r) R :=
  rename oldVar q * ∏ i, kernel i

theorem bitEval_old [CommSemiring R] (w : Fin r → Bool) (q : MvPolynomial (V ⊕ Fin r) R) :
    bitEval w (rename oldVar q) = rename Sum.inl (bitEval w q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [bitEval]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    cases v with
    | inl v => simp [map_mul, hp, oldVar, bitEval]
    | inr i => cases h : w i <;> simp [map_mul, hp, oldVar, bitEval, h]

theorem bitEval_kernel [CommRing R] (w : Fin r → Bool) (i : Fin r) :
    bitEval (R := R) (V := V ⊕ Fin r) w (kernel i) = factor (w i) i := by
  cases h : w i <;> simp [bitEval, factor, kernel, h]

theorem tableVerifier_sum [CommRing R] (q : MvPolynomial (V ⊕ Fin r) R) :
    table (fun e => bitEval e q) = ∑ e, bitEval e (tableVerifier q) := by
  classical
  simp only [table, tableVerifier, map_mul, bitEval_old, map_prod, bitEval_kernel]

end
end BoolML
```
