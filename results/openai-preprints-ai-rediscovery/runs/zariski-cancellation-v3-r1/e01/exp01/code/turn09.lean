import Mathlib

namespace Problem

def P : Prop :=
  ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A], Algebra.FiniteType ℂ A →
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)


open Polynomial in
theorem kr_unit_fiber_lift {R : Type*} [CommRing R] (d : ℕ) (z t : R) :
    ∃ y : Polynomial R,
      let K := 1 + X + (1 + X)^d * y + C (z^2 + t^3)
      K.eval 0 = 0 ∧ K.derivative.eval 0 = 0 := by
  let q : R := -(1 + z^2 + t^3)
  refine ⟨C q + X * C (-1 - (d : R) * q), ?_⟩
  dsimp only
  constructor
  · simp [q] <;> ring
  · simp [derivative_add, derivative_mul, derivative_pow] <;> ring

open Polynomial in
theorem kr_binary_fiber_jet {R : Type*} [CommRing R] (α β γ δ : R)
    (a b K E : Polynomial R) (hK : K.eval 0 = 0) (hK' : K.derivative.eval 0 = 0)
    (h : a * (a + C α * a^2 + C β * (a*b) + C γ * b^2) + C δ * b^3 =
      1 + X + K * E) :
    let A := a.eval 0
    let B := b.eval 0
    A * (A + α*A^2 + β*(A*B) + γ*B^2) + δ*B^3 = 1 ∧
      a.derivative.eval 0 * (2*A + 3*α*A^2 + 2*β*A*B + γ*B^2) +
      b.derivative.eval 0 * (β*A^2 + 2*γ*A*B + 3*δ*B^2) = 1 := by
  dsimp only
  constructor
  · simpa [hK] using congrArg (fun p : Polynomial R => p.eval 0) h
  · have hd := congrArg (fun p : Polynomial R => p.derivative.eval 0) h
    simp [derivative_add, derivative_mul, derivative_pow, hK, hK'] at hd
    linear_combination hd



end Problem
