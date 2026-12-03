import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


section
variable {A B : Type*} [CommRing A] [CommRing B]

theorem divLift_rep_of_terminates
    (π : A →+* B) (σ : B →+* A) (F : A) (δ : A → A)
    (hδ : ∀ a, a = σ (π a) + F * δ a) :
    ∀ (k : ℕ) (a : A), (δ^[k]) a = 0 →
      ∃ p : Polynomial B, p.eval₂ σ F = a := by
  intro k
  induction k with
  | zero =>
    intro a ha
    have hz : a = 0 := by simpa using ha
    exact ⟨0, by simp [hz]⟩
  | succ k ih =>
    intro a ha
    have hk : (δ^[k]) (δ a) = 0 := by
      simpa only [Function.iterate_succ_apply] using ha
    obtain ⟨p, hp⟩ := ih (δ a) hk
    refine ⟨Polynomial.C (π a) + Polynomial.X * p, ?_⟩
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_mul, hp] using (hδ a).symm

theorem divLift_rem_horner [IsDomain A]
    (π : A →+* B) (σ : B →+* A) (F : A) (δ : A → A)
    (hσ : ∀ b, π (σ b) = b) (hF : π F = 0) (hn : F ≠ 0)
    (hδ : ∀ a, a = σ (π a) + F * δ a) (b : B) (r : A) :
    δ (σ b + F * r) = r := by
  have h := hδ (σ b + F * r)
  rw [map_add, map_mul, hσ, hF, zero_mul, add_zero] at h
  exact mul_left_cancel₀ hn (add_left_cancel h).symm

end

#check Polynomial.recOnHorner
#check Polynomial.induction_on
#check Polynomial.eval₂RingHom
#check Polynomial.eval₂_at_apply
#check MvPolynomial.finSuccEquiv
#check MvPolynomial.aeval_X
#check AlgEquiv.ofBijective



end Problem
