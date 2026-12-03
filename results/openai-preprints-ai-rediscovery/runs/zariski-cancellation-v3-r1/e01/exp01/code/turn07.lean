import Mathlib

namespace Problem

def P : Prop :=
  ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A], Algebra.FiniteType ℂ A →
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)


open Polynomial in
theorem kr_binary_cubic_regular_curve (a b u v : Polynomial ℂ) (α β γ δ c : ℂ)
    (hδ : δ ≠ 0)
    (h : a * (a + C α * a ^ 2 + C β * (a * b) + C γ * b ^ 2) +
      C δ * b ^ 3 = C c)
    (hbez : u * (2*a + 3*C α*a^2 + 2*C β*a*b + C γ*b^2) +
      v * (C β*a^2 + 2*C γ*a*b + 3*C δ*b^2) = 1) :
    a.natDegree = 0 ∧ b.natDegree = 0 := by
  let F := 2*a + 3*C α*a^2 + 2*C β*a*b + C γ*b^2
  let G := C β*a^2 + 2*C γ*a*b + 3*C δ*b^2
  change u * F + v * G = 1 at hbez
  have hba : b.natDegree ≤ a.natDegree := by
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
  suffices ha₀ : a.natDegree = 0 by exact ⟨ha₀, by omega⟩
  by_contra ha₀
  have ha : 0 < a.natDegree := Nat.pos_of_ne_zero ha₀
  have hchain : F * a.derivative + G * b.derivative = 0 := by
    have hd := congrArg Polynomial.derivative h
    norm_num [derivative_add, derivative_mul, derivative_pow] at hd
    simp only [map_ofNat] at hd
    dsimp [F, G]
    linear_combination hd
  let E := a * F + b * G
  have he : a^2 = C (3*c) - E := by
    dsimp [E, F, G]
    simp only [map_mul, map_ofNat]
    linear_combination 3 * h
  have heuler : 2 * a.natDegree ≤ E.natDegree := by
    have ht := congrArg Polynomial.natDegree he
    have hu := natDegree_sub_le (C (3*c)) E
    simp only [natDegree_pow] at ht
    simp only [natDegree_C, Nat.zero_max] at hu
    omega
  let H := v * a.derivative - u * b.derivative
  have hA : H * G = a.derivative := by
    dsimp [H]
    linear_combination a.derivative * hbez - u * hchain
  have hB : H * F = -b.derivative := by
    dsimp [H]
    linear_combination v * hchain - b.derivative * hbez
  have hH : H ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hA
    exact ha₀ (derivative_eq_zero.mp hA.symm)
  have hE : E ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at heuler
    omega
  have hw : H * E = b * a.derivative - a * b.derivative := by
    dsimp only [E]
    linear_combination a * hB + b * hA
  have hd := congrArg Polynomial.natDegree hw
  rw [natDegree_mul hH hE] at hd
  have ha' := natDegree_derivative_lt ha₀
  have hb' : b.derivative.natDegree < a.natDegree := by
    by_cases hz : b.natDegree = 0
    · simpa [derivative_eq_zero.mpr hz] using ha
    · exact lt_of_lt_of_le (natDegree_derivative_lt hz) hba
  have h₁ := natDegree_mul_le (p := b) (q := a.derivative)
  have h₂ := natDegree_mul_le (p := a) (q := b.derivative)
  have h₃ := natDegree_sub_le (b * a.derivative) (a * b.derivative)
  omega



end Problem
