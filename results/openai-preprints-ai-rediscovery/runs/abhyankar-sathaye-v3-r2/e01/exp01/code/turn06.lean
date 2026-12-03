import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


namespace PlateauWitness
noncomputable section

abbrev A := MvPolynomial (Fin 3) ℂ
def x : A := MvPolynomial.X 0
def y : A := MvPolynomial.X 1
def z : A := MvPolynomial.X 2
def W (m : ℕ) : A := y + z * x ^ m
def F (m : ℕ) : A := x + W m ^ 2
def weight (m : ℕ) : A := MvPolynomial.C (m : ℂ) * z * x ^ (m - 1)
def D (m : ℕ) : Derivation ℂ A A :=
  MvPolynomial.pderiv 0 - weight m • MvPolynomial.pderiv 1

@[simp] theorem Dx (m : ℕ) : D m x = 1 := by
  simp [D, x, MvPolynomial.pderiv_X]

@[simp] theorem Dy (m : ℕ) : D m y = -weight m := by
  simp [D, y, MvPolynomial.pderiv_X, smul_eq_mul]

@[simp] theorem Dz (m : ℕ) : D m z = 0 := by
  simp [D, z, MvPolynomial.pderiv_X]

theorem Dmon (m r : ℕ) (c : A) (hc : D m c = 0) :
    D m (c * x ^ r) = (r • c) * x ^ (r - 1) := by
  rw [(D m).leibniz, (D m).leibniz_pow, hc, Dx]
  simp [smul_eq_mul, nsmul_eq_mul] <;> ring

@[simp] theorem DW (m : ℕ) : D m (W m) = 0 := by
  rw [W, map_add, Dy, Dmon _ _ _ (Dz _)]
  simp [weight, nsmul_eq_mul]

@[simp] theorem DF (m : ℕ) : D m (F m) = 1 := by
  rw [F, map_add, Dx, (D m).leibniz_pow, DW]
  simp

theorem killMon (m r : ℕ) (c : A) (hc : D m c = 0) :
    (⇑(D m))^[r+1] (c * x ^ r) = 0 := by
  induction r generalizing c with
  | zero => simpa using hc
  | succ r ih =>
    rw [Function.iterate_succ_apply, Dmon _ _ _ hc, Nat.succ_sub_one]
    apply ih
    simp [hc]

theorem kill_generators {m : ℕ} (hm : 0 < m) (i : Fin 3) :
    (⇑(D m))^[m+1] (MvPolynomial.X i) = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  fin_cases i
  · change (⇑(D (r+1)))^[r+1+1] x = 0
    rw [Function.iterate_succ_apply, Dx, Function.iterate_succ_apply,
      (D _).map_one_eq_zero, Function.iterate_fixed (map_zero (D _))]
  · change (⇑(D (r+1)))^[r+1+1] y = 0
    rw [Function.iterate_succ_apply, Dy]
    have he : -weight (r+1) = (-((r+1) • z)) * x ^ r := by
      simp [weight, nsmul_eq_mul]
    rw [he]
    apply killMon
    simp
  · change (⇑(D (r+1)))^[r+1+1] z = 0
    rw [Function.iterate_succ_apply, Dz, Function.iterate_fixed (map_zero (D _))]

#check MvPolynomial.totalDegree_mul
#check MvPolynomial.totalDegree_pow
#check MvPolynomial.totalDegree_neg
#check MvPolynomial.totalDegree_C
#check MvPolynomial.totalDegree_X
#check Polynomial.coeff_natDegree
#check Polynomial.leadingCoeff_ne_zero
end
end PlateauWitness



end Problem
