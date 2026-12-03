```lean
open MvPolynomial
open Finset.HasAntidiagonal

inductive LiftOp (V : Type) (t : ℕ) where
  | var (v : V)
  | scalar
  | add (a b : Fin t)
  | mul (a b : Fin t)

def predGate {s : ℕ} (t : Fin s) (i : Fin t.val) : Fin s :=
  ⟨i.val, i.isLt.trans t.isLt⟩

noncomputable def LiftOp.positive {k V W : Type} [CommSemiring k] {t : ℕ}
    (o : LiftOp V t) (x : V → W) (h : Fin t → ℕ → MvPolynomial W k)
    (j : ℕ) : MvPolynomial W k :=
  match o with
  | .var v => if j = 1 then X (x v) else 0
  | .scalar => 0
  | .add a b => h a j + h b j
  | .mul a b => ∑ ab ∈ antidiagonal j, h a ab.1 * h b ab.2

noncomputable def liftLayer {k V W : Type} [CommSemiring k] {s : ℕ}
    (o : ∀ t : Fin s, LiftOp V t.val) (x : V → W) (z : Fin s → W)
    (t : Fin s) (j : ℕ) : MvPolynomial W k :=
  if j = 0 then X (z t)
  else (o t).positive x (fun i a => liftLayer o x z (predGate t i) a) j
termination_by t.val
decreasing_by exact i.isLt

theorem layer_pair_budget (t j a b : ℕ) (hj : 0 < j) (hab : a + b = j) :
    (if a = 0 then 1 else t*a) + (if b = 0 then 1 else t*b) ≤ (t+1)*j := by
  subst j
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
  split_ifs <;> first | omega | (subst_vars; simp_all <;> omega)

theorem liftLayer_degree {k V W : Type} [CommSemiring k] {s : ℕ}
    (o : ∀ t : Fin s, LiftOp V t.val) (x : V → W) (z : Fin s → W)
    (t : Fin s) (j : ℕ) :
    (liftLayer (k := k) o x z t j).totalDegree ≤
      if j = 0 then 1 else (t.val+1)*j := by
  rw [liftLayer]
  split_ifs with hj
  · exact totalDegree_X_le
  have ih (a : Fin t.val) (b : ℕ) :
      (liftLayer (k := k) o x z (predGate t a) b).totalDegree ≤
        if b = 0 then 1 else t.val*b := by
    refine (liftLayer_degree o x z (predGate t a) b).trans ?_
    split_ifs
    · rfl
    · exact Nat.mul_le_mul_right _ a.isLt
  have ht : t.val*j ≤ (t.val+1)*j := Nat.mul_le_mul_right _ (Nat.le_succ _)
  cases o t with
  | var v =>
    simp only [LiftOp.positive]
    split_ifs with h
    · subst j
      simpa using (totalDegree_X_le (R := k) (s := x v)).trans (Nat.succ_le_succ (Nat.zero_le t.val))
    · simp
  | scalar => simp [LiftOp.positive]
  | add a b =>
    apply (totalDegree_add _ _).trans
    exact max_le ((by simpa [hj] using ih a j : _ ≤ t.val*j).trans ht)
      ((by simpa [hj] using ih b j : _ ≤ t.val*j).trans ht)
  | mul a b =>
    apply totalDegree_finsetSum_le
    intro ab hab
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add (ih a ab.1) (ih b ab.2)).trans
      (layer_pair_budget _ _ _ _ (Nat.pos_of_ne_zero hj) (Finset.mem_antidiagonal.mp hab)))
termination_by t.val
decreasing_by exact a.isLt

#check MvPolynomial.totalDegree_X_le
#check Finset.mem_antidiagonal
#check MvPolynomial.eval₂Hom
#check MvPolynomial.aeval_X
#check MvPolynomial.aeval_C
#check Polynomial.coeff_mul
#check Polynomial.coeff_monomial
#check Polynomial.eval₂_at_apply
#check Polynomial.eval_eq_sum_range
#check Polynomial.as_sum_range_C_mul_X_pow
#check Polynomial.natDegree_sum_le_of_forall_le
#check Polynomial.natDegree_prod_le
#check Polynomial.natDegree_pow_le
#check MvPolynomial.aeval_monomial
#check MvPolynomial.le_totalDegree
#check MvPolynomial.homogeneousComponent_of_mem
#check MvPolynomial.isHomogeneous_X
#check MvPolynomial.isHomogeneous_C
#check Polynomial.evalRingHom
```
