import Mathlib

/-!
# Stanley's Schur-positivity conjecture for Makhlin's polynomials fails (MathOverflow 190646)

I. Makhlin, MathOverflow question 190646 (December 2014): "Consider a sequence of nonnegative
integers λ = (λ_1, …, λ_n) with λ_i ≥ λ_{i+1} + 2 […] consider the polynomial
P_λ(x_1, …, x_n; t) = Σ_{σ∈S_n} σ(x_1^{λ_1} ⋯ x_n^{λ_n} ∏_{i<j} (x_i − t x_j)/(x_i − x_j)).
[…] I strongly believe that with our assumption on λ in place the polynomial P_λ(x_1, …, x_n; −t)
has positive coefficients."

R. Stanley, comment of December 21, 2014: "under your condition on λ, the expansion of
P_λ(x;−t) in terms of Schur functions has coefficients that are polynomials in t with nonnegative
coefficients."

Formalisation.
* `Poly n` is ℤ[t][x_0, …, x_{n-1}] and `RatFn n` its field of fractions (rational functions in
  x and t). `P lam s` is Makhlin's sum, written out literally in `RatFn n`, with the parameter t
  replaced by `s ∈ ℤ[t]`; so P_λ(x; −t) is `P lam (-X)`. A permutation σ acts by x_i ↦ x_{σ(i)}.
* `schur μ` is the Schur polynomial in n variables by Jacobi's bialternant formula
  s_μ = det(x_i^{μ_j + n − j}) / det(x_i^{n − j}) = Alt(x^{μ+δ}) / ∏_{i<j} (x_i − x_j).
* `StanleyConjecture`: for every n and every admissible λ there are c_μ ∈ ℕ[t], finitely many
  nonzero, indexed by partitions μ with at most n parts, such that P_λ(x; −t) = Σ c_μ(t) s_μ.
* `MakhlinMonomial`: Makhlin's own question. For every n and every admissible λ, P_λ(x; −t) is a
  polynomial in ℤ[t][x_1, …, x_n] whose coefficient of every monomial x^α t^k is nonnegative.

`not_stanleyConjecture` refutes it with n = 6, λ = (10, 8, 6, 4, 2, 0): any such expansion would
have as coefficient of s_(6,6,6,4,4,4) a polynomial whose t¹¹ coefficient is −1.
-/

namespace HallLittlewoodSchur

open MvPolynomial Finset Equiv

/-- ℤ[t][x_0, …, x_{n-1}]: polynomials in n variables with coefficients in ℤ[t]. -/
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) (Polynomial ℤ)

/-- Rational functions in x_0, …, x_{n-1} and t. -/
abbrev RatFn (n : ℕ) := FractionRing (Poly n)

/-- The embedding of polynomials into rational functions. -/
noncomputable abbrev ι {n : ℕ} : Poly n →+* RatFn n := algebraMap (Poly n) (RatFn n)

/-- Makhlin's condition: λ_i ≥ λ_{i+1} + 2 (entries are nonnegative integers). -/
def Admissible {n : ℕ} (lam : Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → lam j + 2 ≤ lam i

/-- Makhlin's polynomial P_λ(x; s) = Σ_σ σ(x^λ ∏_{i<j} (x_i − s x_j)/(x_i − x_j)), as a rational
function, with σ acting by x_i ↦ x_{σ(i)}. -/
noncomputable def P {n : ℕ} (lam : Fin n → ℕ) (s : Polynomial ℤ) : RatFn n :=
  ∑ σ : Perm (Fin n), ι (∏ i, X (σ i) ^ lam i) *
    ∏ i, ∏ j ∈ Ioi i, (ι (X (σ i) - C s * X (σ j)) / ι (X (σ i) - X (σ j)))

/-- The Vandermonde product Δ = ∏_{i<j} (x_i − x_j). -/
noncomputable def vdm (n : ℕ) : Poly n := ∏ i, ∏ j ∈ Ioi i, (X i - X j)

/-- Antisymmetrisation Alt(f) = Σ_σ sign(σ) σ(f). -/
noncomputable def alt {n : ℕ} (f : Poly n) : Poly n :=
  ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : Poly n) * rename σ f

/-- The monomial x^e = x_0^{e_0} ⋯ x_{n-1}^{e_{n-1}}. -/
noncomputable def xpow {n : ℕ} (e : Fin n → ℕ) : Poly n := ∏ i, X i ^ e i

/-- δ = (n − 1, n − 2, …, 0). -/
def δ (n : ℕ) : Fin n → ℕ := fun i => n - 1 - i

/-- The Schur polynomial in n variables (Jacobi's bialternant): s_μ = Alt(x^{μ+δ}) / Δ. -/
noncomputable def schur {n : ℕ} (μ : Fin n → ℕ) : RatFn n :=
  ι (alt (xpow (μ + δ n))) / ι (vdm n)

/-- Stanley's conjecture: for every admissible λ, P_λ(x; −t) = Σ_μ c_μ(t) s_μ with c_μ ∈ ℕ[t],
finitely many nonzero, μ ranging over partitions with at most n parts (weakly decreasing
`Fin n → ℕ`). -/
def StanleyConjecture : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℕ), Admissible lam →
    ∃ c : (Fin n → ℕ) →₀ Polynomial ℕ, (∀ μ ∈ c.support, Antitone μ) ∧
      P lam (-Polynomial.X) =
        ∑ μ ∈ c.support, ι (C ((c μ).map (Nat.castRingHom ℤ))) * schur μ

/-- Makhlin's own question (revision 4 of December 17, 2014): "with our assumption on λ in place
the polynomial P_λ(x_1, …, x_n; −t) has positive coefficients". Read as: for every n and every
admissible λ, P_λ(x; −t) is a polynomial in ℤ[t][x_1, …, x_n] (some `p : Poly n` equal to it as a
rational function) in which the coefficient of every monomial x^α t^k is nonnegative. -/
def MakhlinMonomial : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℕ), Admissible lam →
    ∃ p : Poly n, ι p = P lam (-Polynomial.X) ∧
      ∀ (α : Fin n →₀ ℕ) (k : ℕ), 0 ≤ (p.coeff α).coeff k

end HallLittlewoodSchur
