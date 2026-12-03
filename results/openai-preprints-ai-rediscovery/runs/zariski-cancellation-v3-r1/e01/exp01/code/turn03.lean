import Mathlib

namespace Problem

def P : Prop :=
  ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A], Algebra.FiniteType ℂ A →
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)


open Polynomial in
theorem kr_quadratic_chord (k : ℕ) (f p q r s : Polynomial ℂ)
    (hf : 2 ≤ f.natDegree) (hp : p.natDegree ≤ 3)
    (hfp : f ∣ p) (hfr : f ∣ r) (hfs : f ∣ s)
    (h : p + p ^ (k + 2) * q + r ^ 2 + s ^ 3 = 0) :
    p = 0 := by
  obtain ⟨a, ha⟩ := hfp
  obtain ⟨b, hb⟩ := hfr
  obtain ⟨c, hc⟩ := hfs
  have he : p = -(p ^ k * p ^ 2 * q + r ^ 2 + s ^ 3) := by
    rw [pow_add] at h
    linear_combination h
  have hd : f ^ 2 ∣ p := by
    refine ⟨-(p ^ k * a ^ 2 * q + b ^ 2 + f * c ^ 3), ?_⟩
    calc
      p = _ := he
      _ = _ := by rw [ha, hb, hc]; ring
  by_contra hn
  have hle := natDegree_le_of_dvd hd hn
  rw [natDegree_pow] at hle
  omega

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
    simpa using congrArg (fun F : Polynomial ℂ => F.eval 0) h₁
  obtain ⟨a₁, ha₁⟩ := hxa
  have he₂ : X * (X * a₁ ^ 2 + b ^ 3) = 0 := calc
    _ = a ^ 2 + X * b ^ 3 := by rw [ha₁]; ring
    _ = 0 := h₁
  have h₂ := (mul_eq_zero.mp he₂).resolve_left X_ne_zero
  have hxb : X ∣ b := by
    apply X_dvd_iff.mpr
    simpa using congrArg (fun F : Polynomial ℂ => F.eval 0) h₂
  obtain ⟨b₁, hb₁⟩ := hxb
  exact ⟨⟨a₁, by rw [ha, ha₁]; ring⟩, ⟨b₁, by rw [hb, hb₁]; ring⟩⟩



end Problem
