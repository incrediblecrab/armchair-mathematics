import Mathlib

namespace Problem

def P : Prop :=
  ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A], Algebra.FiniteType ℂ A →
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)


theorem kr_rank_one_pencil (A B C : ℂ)
    (hdet : ∀ t : ℂ, (1 + t*A) * (t*C) = (t*B)^2)
    (hnz : ∀ t : ℂ, 1 + t*A ≠ 0 ∨ t*B ≠ 0 ∨ t*C ≠ 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have hp := hdet 1
  have hm := hdet (-1)
  have hc : C = 0 := by linear_combination (hp - hm) / 2
  have hb₂ : B^2 = 0 := by simpa [hc] using hp.symm
  have hb : B = 0 := by simpa using hb₂
  refine ⟨?_, hb, hc⟩
  by_contra ha
  have ht := hnz (-(A⁻¹))
  simp [hb, hc, ha] at ht

open Polynomial in
theorem kr_cubic_chord_flat (k : ℕ) (p q r s : Polynomial ℂ)
    (hp : p.natDegree ≤ 3)
    (h₁ : X * (X - 1) ∣ p) (h₂ : X * (X - 1) ∣ r) (h₃ : X * (X - 1) ∣ s)
    (h : p + p^(k+2)*q + r^2 + s^3 = 0) :
    p = 0 ∧ X^2 ∣ r ∧ X^2 ∣ s := by
  let f : Polynomial ℂ := X * (X - 1)
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨c, hc⟩ := h₃
  change p = f * a at ha
  change r = f * b at hb
  change s = f * c at hc
  have hf : f.natDegree = 2 := by
    dsimp [f]
    rw [show (X - 1 : Polynomial ℂ) = X - C 1 by simp, natDegree_mul X_ne_zero
      (X_sub_C_ne_zero 1), natDegree_X, natDegree_X_sub_C]
  have hd : f^2 ∣ p := by
    refine ⟨-(p^k*a^2*q + b^2 + f*c^3), ?_⟩
    calc
      p = -(p^k*p^2*q + r^2 + s^3) := by
        rw [pow_add] at h
        linear_combination h
      _ = _ := by rw [ha, hb, hc]; ring
  have hp₀ : p = 0 := by
    by_contra hn
    have hl := natDegree_le_of_dvd hd hn
    rw [natDegree_pow, hf] at hl
    omega
  have hcus : r^2 + s^3 = 0 := by simpa [hp₀] using h
  let B : Polynomial ℂ := (X - 1)*b
  let C₁ : Polynomial ℂ := (X - 1)*c
  have hr : r = X * B := by rw [hb]; dsimp [f, B]; ring
  have hs : s = X * C₁ := by rw [hc]; dsimp [f, C₁]; ring
  have he : X^2 * (B^2 + X*C₁^3) = 0 := calc
    _ = r^2 + s^3 := by rw [hr, hs]; ring
    _ = 0 := hcus
  have he₁ := (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 X_ne_zero)
  have hB : X ∣ B := by
    apply X_dvd_iff.mpr
    simpa [coeff_zero_eq_eval_zero] using congrArg (fun F : Polynomial ℂ => F.eval 0) he₁
  obtain ⟨B₁, hB₁⟩ := hB
  have he₂ : X * (X*B₁^2 + C₁^3) = 0 := calc
    _ = B^2 + X*C₁^3 := by rw [hB₁]; ring
    _ = 0 := he₁
  have he₃ := (mul_eq_zero.mp he₂).resolve_left X_ne_zero
  have hC : X ∣ C₁ := by
    apply X_dvd_iff.mpr
    simpa [coeff_zero_eq_eval_zero] using congrArg (fun F : Polynomial ℂ => F.eval 0) he₃
  obtain ⟨C₂, hC₂⟩ := hC
  exact ⟨hp₀, ⟨B₁, by rw [hr, hB₁]; ring⟩, ⟨C₂, by rw [hs, hC₂]; ring⟩⟩



end Problem
