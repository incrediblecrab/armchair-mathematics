import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


namespace Plateau

noncomputable section

abbrev A := MvPolynomial (Fin 3) ℂ

def x : A := MvPolynomial.X 0
def y : A := MvPolynomial.X 1
def z : A := MvPolynomial.X 2
def W (m : ℕ) : A := y + z * x ^ m
def F (m : ℕ) : A := x + W m ^ 2

def forwardMap (m : ℕ) : A →ₐ[ℂ] A :=
  MvPolynomial.aeval ![F m, W m, z]

def inverseMap (m : ℕ) : A →ₐ[ℂ] A :=
  MvPolynomial.aeval ![x - y ^ 2, y - z * (x - y ^ 2) ^ m, z]

def coordinates (m : ℕ) : A ≃ₐ[ℂ] A :=
  AlgEquiv.ofAlgHom (forwardMap m) (inverseMap m)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;>
        simp [AlgHom.comp_apply, forwardMap, inverseMap, F, W, x, y, z,
          MvPolynomial.aeval_X])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;>
        simp [AlgHom.comp_apply, forwardMap, inverseMap, F, W, x, y, z,
          MvPolynomial.aeval_X])

theorem isCoordinate (m : ℕ) : IsCoordinate 3 (F m) := by
  refine ⟨coordinates m, 0, ?_⟩
  change forwardMap m (MvPolynomial.X 0) = F m
  simp [forwardMap, MvPolynomial.aeval_X]

def flow (m : ℕ) : A →ₐ[ℂ] Polynomial A :=
  MvPolynomial.aeval
    ![Polynomial.C x + Polynomial.X,
      Polynomial.C (W m) - Polynomial.C z * (Polynomial.C x + Polynomial.X) ^ m,
      Polynomial.C z]

theorem flow_W (m : ℕ) : flow m (W m) = Polynomial.C (W m) := by
  simp [flow, W, x, y, z, MvPolynomial.aeval_X]

theorem flow_F (m : ℕ) : flow m (F m) = Polynomial.C (F m) + Polynomial.X := by
  rw [F, map_add, map_pow, flow_W]
  simp [flow, x, MvPolynomial.aeval_X, F] <;> ring

end
end Plateau



end Problem
