import Mathlib

namespace Problem

def P : Prop :=
  ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A], Algebra.FiniteType ℂ A →
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)


open Polynomial in
theorem kr_binary_cubic_degree_order (a b : Polynomial ℂ) (α β γ δ c : ℂ)
    (hδ : δ ≠ 0)
    (h : a * (a + C α * a ^ 2 + C β * (a * b) + C γ * b ^ 2) +
      C δ * b ^ 3 = C c) :
    b.natDegree ≤ a.natDegree := by
  by_contra! hlt
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hlt
  let K := a + C α * a ^ 2 + C β * (a * b) + C γ * b ^ 2
  have he : C δ * b ^ 3 = C c - a * K := by
    dsimp [K]
    linear_combination h
  have ht := congrArg Polynomial.natDegree he
  rw [natDegree_mul (C_ne_zero.mpr hδ) (pow_ne_zero 3 hb), natDegree_C,
    zero_add, natDegree_pow] at ht
  have h₁ := natDegree_mul_le (p := C α) (q := a ^ 2)
  have h₂ := natDegree_mul_le (p := C β) (q := a * b)
  have h₃ := natDegree_mul_le (p := C γ) (q := b ^ 2)
  have h₄ := natDegree_mul_le (p := a) (q := b)
  have h₅ := natDegree_add_le a (C α * a ^ 2)
  have h₆ := natDegree_add_le (a + C α * a ^ 2) (C β * (a * b))
  have h₇ := natDegree_add_le (a + C α * a ^ 2 + C β * (a * b)) (C γ * b ^ 2)
  change K.natDegree ≤ _ at h₇
  have h₈ := natDegree_mul_le (p := a) (q := K)
  have h₉ := natDegree_sub_le (C c) (a * K)
  simp only [natDegree_C, natDegree_pow, zero_add, Nat.zero_max] at h₁ h₂ h₃ h₉
  omega

open Polynomial in
theorem kr_binary_cubic_euler (a b : Polynomial ℂ) (α β γ δ c : ℂ)
    (ha : 0 < a.natDegree)
    (h : a * (a + C α * a ^ 2 + C β * (a * b) + C γ * b ^ 2) +
      C δ * b ^ 3 = C c) :
    let F := 2*a + 3*C α*a^2 + 2*C β*a*b + C γ*b^2
    let G := C β*a^2 + 2*C γ*a*b + 3*C δ*b^2
    2 * a.natDegree ≤ (a*F + b*G).natDegree := by
  dsimp only
  let E := a * (2*a + 3*C α*a^2 + 2*C β*a*b + C γ*b^2) +
    b * (C β*a^2 + 2*C γ*a*b + 3*C δ*b^2)
  change 2 * a.natDegree ≤ E.natDegree
  have he : a^2 = C (3*c) - E := by
    dsimp [E]
    push_cast
    linear_combination 3 * h
  have ht := congrArg Polynomial.natDegree he
  have hu := natDegree_sub_le (C (3*c)) E
  simp only [natDegree_pow] at ht
  simp only [natDegree_C, Nat.zero_max] at hu
  omega



end Problem
