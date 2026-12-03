import Mathlib

namespace Problem

def P : Prop :=
  ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A], Algebra.FiniteType ℂ A →
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)


open Polynomial in
theorem kr_cusp_chord_tangent (r s : Polynomial ℂ) (hr : X ∣ r) (hs : X ∣ s)
    (h : r ^ 2 + s ^ 3 = 0) : X ^ 2 ∣ r ∧ X ^ 2 ∣ s := by
  obtain ⟨a, ha⟩ := hr
  obtain ⟨b, hb⟩ := hs
  have he : X ^ 2 * (a ^ 2 + X * b ^ 3) = 0 := calc
    _ = r ^ 2 + s ^ 3 := by rw [ha, hb]; ring
    _ = 0 := h
  have h₁ := (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 X_ne_zero)
  have hxa : X ∣ a := by
    apply X_dvd_iff.mpr
    simpa [coeff_zero_eq_eval_zero] using congrArg (fun F : Polynomial ℂ => F.eval 0) h₁
  obtain ⟨a₁, ha₁⟩ := hxa
  have he₂ : X * (X * a₁ ^ 2 + b ^ 3) = 0 := calc
    _ = a ^ 2 + X * b ^ 3 := by rw [ha₁]; ring
    _ = 0 := h₁
  have h₂ := (mul_eq_zero.mp he₂).resolve_left X_ne_zero
  have hxb : X ∣ b := by
    apply X_dvd_iff.mpr
    simpa [coeff_zero_eq_eval_zero] using congrArg (fun F : Polynomial ℂ => F.eval 0) h₂
  obtain ⟨b₁, hb₁⟩ := hxb
  exact ⟨⟨a₁, by rw [ha, ha₁]; ring⟩, ⟨b₁, by rw [hb, hb₁]; ring⟩⟩

open Polynomial in
theorem kr_wronskian_degree (a b : Polynomial ℂ)
    (ha : 0 < a.natDegree) (hb : b.natDegree ≤ a.natDegree) :
    (b * a.derivative - a * b.derivative).natDegree < 2 * a.natDegree := by
  have ha' := natDegree_derivative_lt (Nat.ne_of_gt ha)
  have hb' : b.derivative.natDegree < a.natDegree := by
    by_cases h : b.natDegree = 0
    · simpa [derivative_eq_zero.mpr h] using ha
    · exact lt_of_lt_of_le (natDegree_derivative_lt h) hb
  have h₁ := natDegree_mul_le (p := b) (q := a.derivative)
  have h₂ := natDegree_mul_le (p := a) (q := b.derivative)
  have h₃ := natDegree_sub_le (b * a.derivative) (a * b.derivative)
  omega

open Polynomial in
theorem kr_cubic_curve_obstruction (a b F G u v : Polynomial ℂ)
    (ha : 0 < a.natDegree) (hb : b.natDegree ≤ a.natDegree)
    (hbez : u * F + v * G = 1)
    (hchain : F * a.derivative + G * b.derivative = 0)
    (heuler : 2 * a.natDegree ≤ (a * F + b * G).natDegree) : False := by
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
    exact (Nat.ne_of_gt ha) (derivative_eq_zero.mp hA.symm)
  have hFG : a * F + b * G ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at heuler
    omega
  have hw : H * (a * F + b * G) = b * a.derivative - a * b.derivative := by
    linear_combination a * hB + b * hA
  have hd := congrArg Polynomial.natDegree hw
  rw [natDegree_mul hH hFG] at hd
  have hlt := kr_wronskian_degree a b ha hb
  omega



end Problem
