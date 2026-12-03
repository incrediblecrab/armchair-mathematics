import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


theorem affine_derivative_separator (a b c d e f : ℂ)
    (H : ∀ u v : ℂ, a*u + b*v + c ≠ 0 ∨ d*u + e*v + f ≠ 0) :
    ∃ s t : ℂ, s*a + t*d = 0 ∧ s*b + t*e = 0 ∧ s*c + t*f ≠ 0 := by
  have det : a*e - d*b = 0 := by
    by_contra hn
    have hi := mul_inv_cancel₀ hn
    rcases H ((b*f-e*c)/(a*e-d*b)) ((d*c-a*f)/(a*e-d*b)) with h | h
    · apply h
      simp only [div_eq_mul_inv]
      linear_combination -c * hi
    · apply h
      simp only [div_eq_mul_inv]
      linear_combination -f * hi
  by_cases hx : d*c - a*f = 0
  · by_cases hy : e*c - b*f = 0
    · have single (A C D F : ℂ) (hd : D*C - A*F = 0)
          (h : ∀ x : ℂ, A*x+C ≠ 0 ∨ D*x+F ≠ 0) : A = 0 ∧ D = 0 := by
        constructor
        · by_contra hn
          rcases h (-C/A) with hh | hh <;> apply hh
          · field_simp [hn] <;> ring
          · field_simp [hn] <;> linear_combination -hd
        · by_contra hn
          rcases h (-F/D) with hh | hh <;> apply hh
          · field_simp [hn] <;> linear_combination hd
          · field_simp [hn] <;> ring
      obtain ⟨rfl, rfl⟩ := single a c d f hx (fun x => by simpa using H x 0)
      obtain ⟨rfl, rfl⟩ := single b c e f hy (fun x => by simpa using H 0 x)
      rcases H 0 0 with h | h
      · exact ⟨1, 0, by simp, by simp, by simpa using h⟩
      · exact ⟨0, 1, by simp, by simp, by simpa using h⟩
    · exact ⟨e, -b, by linear_combination det, by ring, by simpa [sub_eq_add_neg] using hy⟩
  · exact ⟨d, -a, by ring, by linear_combination -det, by simpa [sub_eq_add_neg] using hx⟩

theorem quadratic_presentation_fiber_separator
    (p q : ℂ → ℂ → ℂ) (r w : ℂ → ℂ) (a b c d e f : ℂ)
    (hp : ∀ u v, p u v = r u + (a*u + c)*v + b*v^2)
    (hq : ∀ u v, q u v = w u + (d*u + f)*v + e*v^2)
    (hinj : ∀ u v v', p u v = p u v' → q u v = q u v' → v = v') :
    ∃ s t m : ℂ, m ≠ 0 ∧
      ∀ u v, s*p u v + t*q u v = s*r u + t*w u + m*v := by
  have H (u v : ℂ) : a*u + (2*b)*v + c ≠ 0 ∨ d*u + (2*e)*v + f ≠ 0 := by
    by_contra! h
    obtain ⟨h₁, h₂⟩ := h
    have hh := hinj u (v+1) (v-1)
      (by simp only [hp]; linear_combination 2 * h₁)
      (by simp only [hq]; linear_combination 2 * h₂)
    have hz : (2 : ℂ) = 0 := by linear_combination hh
    exact (by norm_num : (2 : ℂ) ≠ 0) hz
  obtain ⟨s, t, hu, hv, hm⟩ := affine_derivative_separator a (2*b) c d (2*e) f H
  refine ⟨s, t, s*c+t*f, hm, ?_⟩
  intro u v
  simp only [hp, hq]
  linear_combination (u*v) * hu + (v^2/2) * hv



end Problem
