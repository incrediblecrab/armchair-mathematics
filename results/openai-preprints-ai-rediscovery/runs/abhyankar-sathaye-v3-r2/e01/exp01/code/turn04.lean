import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


namespace PlateauJet
open Polynomial
noncomputable section

abbrev A := MvPolynomial (Fin 3) ℂ
def origin : A →ₐ[ℂ] ℂ := MvPolynomial.aeval ![0, 0, 1]

variable (D : Derivation ℂ A A)

def Traces (a : A) (p : Polynomial ℂ) : Prop :=
  ∀ n : ℕ, ((⇑derivative)^[n] p).eval 0 = origin ((⇑D)^[n] a)

private theorem iter_add' {S : Type*} [Add S] (T : S → S)
    (hT : ∀ a b, T (a + b) = T a + T b) (n : ℕ) (a b : S) :
    T^[n] (a + b) = T^[n] a + T^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, hT, ih]; rfl

variable {D} {a b : A} {p q : Polynomial ℂ}

theorem traces_deriv (ha : Traces D a p) : Traces D (D a) (derivative p) := by
  intro n
  simpa only [Function.iterate_succ_apply] using ha (n + 1)

theorem traces_add (ha : Traces D a p) (hb : Traces D b q) :
    Traces D (a + b) (p + q) := by
  intro n
  rw [iter_add' _ (map_add derivative), iter_add' _ (map_add D), eval_add,
    map_add, ha n, hb n]

theorem traces_mul (ha : Traces D a p) (hb : Traces D b q) :
    Traces D (a * b) (p * q) := by
  intro n
  induction n generalizing a b p q with
  | zero =>
    change (p * q).eval 0 = origin (a * b)
    rw [eval_mul, map_mul, show p.eval 0 = origin a from ha 0,
      show q.eval 0 = origin b from hb 0]
  | succ n ih =>
    have h₁ : D (a * b) = D a * b + a * D b := by rw [D.leibniz]; simp only [smul_eq_mul]; ring
    have h₂ : derivative (p * q) = derivative p * q + p * derivative q := by
      rw [derivative_mul]; ring
    rw [Function.iterate_succ_apply (⇑derivative) n,
      Function.iterate_succ_apply (⇑D) n, h₁, h₂, iter_add' _ (map_add derivative),
      iter_add' _ (map_add D), eval_add, map_add]
    exact congrArg₂ (· + ·) (ih (traces_deriv ha) hb) (ih ha (traces_deriv hb))

theorem traces_iff_coeff : Traces D a p ↔
    ∀ n : ℕ, (n.factorial : ℂ) * p.coeff n = origin ((⇑D)^[n] a) := by
  simp [Traces, coeff_iterate_derivative, nsmul_eq_mul]

def jet (D : Derivation ℂ A A) (a : A) (s : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range s, monomial i (origin ((⇑D)^[i] a) / (i.factorial : ℂ))

theorem jet_coeff (s n : ℕ) :
    (jet D a s).coeff n =
      if n < s then origin ((⇑D)^[n] a) / (n.factorial : ℂ) else 0 := by
  classical
  simp [jet, finset_sum_coeff, coeff_monomial]

theorem traces_jet {s : ℕ} (h : (⇑D)^[s] a = 0) : Traces D a (jet D a s) := by
  apply traces_iff_coeff.mpr
  intro n
  rw [jet_coeff]
  split_ifs with hn
  · have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
    rw [Nat.add_comm s j, Function.iterate_add_apply, h]
    simp [Function.iterate_fixed (map_zero D) j]

end
end PlateauJet



end Problem
