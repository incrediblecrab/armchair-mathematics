import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


abbrev CalRing := MvPolynomial (Fin 3) ℂ

noncomputable def calW (m : ℕ) : CalRing :=
  MvPolynomial.X 2 + MvPolynomial.X 0 ^ m

noncomputable def calV (m : ℕ) : CalRing :=
  MvPolynomial.X 1 + calW m ^ m

noncomputable def calF (m : ℕ) : CalRing :=
  MvPolynomial.X 0 + calV m ^ m

noncomputable def calTo (m : ℕ) : CalRing →ₐ[ℂ] CalRing :=
  MvPolynomial.aeval ![calW m, calV m, calF m]

noncomputable def calFrom (m : ℕ) : CalRing →ₐ[ℂ] CalRing :=
  let x : CalRing := MvPolynomial.X 2 - MvPolynomial.X 1 ^ m
  MvPolynomial.aeval
    ![x, MvPolynomial.X 1 - MvPolynomial.X 0 ^ m, MvPolynomial.X 0 - x ^ m]

theorem calTo_from (m : ℕ) :
    (calTo m).comp (calFrom m) = AlgHom.id ℂ CalRing := by
  ext i
  fin_cases i <;> simp [calFrom, calTo, calF, calV, calW]

theorem calFrom_to (m : ℕ) :
    (calFrom m).comp (calTo m) = AlgHom.id ℂ CalRing := by
  ext i
  fin_cases i <;> simp [calFrom, calTo, calF, calV, calW]

noncomputable def calEquiv (m : ℕ) : CalRing ≃ₐ[ℂ] CalRing :=
  AlgEquiv.ofAlgHom (calTo m) (calFrom m) (calTo_from m) (calFrom_to m)

theorem calPowBound (i : Fin 3) (p : CalRing) (k : ℕ) :
    MvPolynomial.degreeOf i (p ^ k) ≤ k * MvPolynomial.degreeOf i p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    apply le_trans (MvPolynomial.degreeOf_mul_le ..)
    exact Nat.add_le_add_right ih _

theorem calAttainedUpper (m : ℕ) (hm : 1 ≤ m) :
    ∃ (φ : CalRing ≃ₐ[ℂ] CalRing) (i : Fin 3),
      φ (MvPolynomial.X i) = calF m ∧
        ∀ j : Fin 3, MvPolynomial.degreeOf i (φ.symm (MvPolynomial.X j)) ≤ m := by
  refine ⟨calEquiv m, 2, ?_, ?_⟩
  · change calTo m (MvPolynomial.X 2) = calF m
    simp [calTo]
  intro j
  let x : CalRing := MvPolynomial.X 2 - MvPolynomial.X 1 ^ m
  have h0 : MvPolynomial.degreeOf 2 (MvPolynomial.X 0 : CalRing) = 0 := by
    rw [MvPolynomial.degreeOf_X]; decide
  have h1 : MvPolynomial.degreeOf 2 (MvPolynomial.X 1 : CalRing) = 0 := by
    rw [MvPolynomial.degreeOf_X]; decide
  have ht : MvPolynomial.degreeOf 2 (MvPolynomial.X 2 : CalRing) = 1 := by
    simp [MvPolynomial.degreeOf_X]
  have h0m : MvPolynomial.degreeOf 2 ((MvPolynomial.X 0 : CalRing) ^ m) ≤ 0 := by
    simpa only [h0, Nat.mul_zero] using calPowBound 2 (MvPolynomial.X 0) m
  have h1m : MvPolynomial.degreeOf 2 ((MvPolynomial.X 1 : CalRing) ^ m) ≤ 0 := by
    simpa only [h1, Nat.mul_zero] using calPowBound 2 (MvPolynomial.X 1) m
  have hx : MvPolynomial.degreeOf 2 x ≤ 1 :=
    (MvPolynomial.degreeOf_sub_le 2 _ _).trans (max_le ht.le (h1m.trans (by decide)))
  have hxm : MvPolynomial.degreeOf 2 (x ^ m) ≤ m := by
    apply (calPowBound 2 x m).trans
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left m hx
  change MvPolynomial.degreeOf 2 (calFrom m (MvPolynomial.X j)) ≤ m
  rw [calFrom, MvPolynomial.aeval_X]
  fin_cases j
  · exact hx.trans hm
  · exact (MvPolynomial.degreeOf_sub_le 2 _ _).trans
      (max_le (h1.le.trans (Nat.zero_le m)) (h0m.trans (Nat.zero_le m)))
  · exact (MvPolynomial.degreeOf_sub_le 2 _ _).trans
      (max_le (h0.le.trans (Nat.zero_le m)) hxm)



end Problem
