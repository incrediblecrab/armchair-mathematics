import StapledonEhrhart.Statement

/-!
# Stapledon's Conjecture 12.4 (arXiv:1003.5875v3), and its special case with a G-fixed interior lattice point

Stapledon, page 37: "Conjecture 12.4. If φ[t] is a polynomial and h*_i > 0, then the trivial
representation occurs with non-zero multiplicity in φ_i. It may also be interesting to consider the
above conjecture in the special case when P contains a G-fixed lattice point in its interior (in
this case, h_i > 0 for 0 ≤ i ≤ d)."

The setting, φ_i and `IsSetup` are those of `StapledonEhrhart/Statement.lean` (§4 of the paper):
G acts on M′ = ℤ^ι through ρ, P = conv V lies at height 1, is G-invariant and has dimension
rank M, and φ_i(g) is the t^i coefficient of (Σ_m χ_mP(g) t^m) · det(I − ρ(g) t).

* φ[t] is a polynomial in R(G)[[t]] when φ_i = 0 for all large i, that is, φ_i(g) = 0 for every g
  once i is large (`PhiIsPolynomial`).
* h*_i is the t^i coefficient of the h*-polynomial of P, which is φ[t] evaluated at the identity
  (page 2: "If we restrict to the action of the trivial group, then ... φ[t] restricts to the
  h*-polynomial of P"; at g = 1 the relation above is Ehrhart's Σ_m #(mP ∩ M) t^m =
  h*(t)/(1 − t)^(d+1)). So h*_i = φ_i(1).
* The multiplicity of the trivial representation in the virtual character φ_i is
  ⟨φ_i, 1⟩ = (1/|G|) Σ_g φ_i(g) (`trivialMult`).
* "P contains a G-fixed lattice point in its interior": a lattice point v₀ of M′ with ρ(g) v₀ = v₀
  for all g that lies in the interior of P. P is a d-dimensional polytope in the affine hyperplane
  M_ℝ × 1, so its interior is its interior relative to its affine span, Mathlib's
  `intrinsicInterior ℝ P`. (A lattice point of P lies at height 1, so it is a lattice point of
  M × 1.)

`Conjecture124` is the conjecture as printed; `Conjecture124Fixed` adds the hypothesis of the
special case. Every instance of the special case is an instance of the conjecture
(`Conjecture124.fixed`), so refuting the special case also refutes Conjecture 12.4. (Conjecture
12.4 itself was already refuted by Stapledon, arXiv:2311.17273, Example 4.35, and by Clarke and
Kölbl, arXiv:2412.06524, Example 1.6; neither example has an interior lattice point.)
-/

namespace Stapledon124

open Stapledon122 (toReal polytope fixedLatticePoints ehrhartSeries phiSeries phi IsSetup)
open Matrix

section Defs
variable {H : Type} [Group H] [Fintype H] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- ⟨φ_i, 1⟩ = (1/|G|) Σ_g φ_i(g), the multiplicity of the trivial representation in φ_i. -/
noncomputable def trivialMult (ρ : H →* Matrix ι ι ℤ) (V : Finset (ι → ℤ)) (i : ℕ) : ℚ :=
  (∑ g, (phi ρ V i g : ℚ)) / Fintype.card H

/-- φ[t] is a polynomial: φ_i(g) = 0 for all g once i ≥ N. -/
def PhiIsPolynomial (ρ : H →* Matrix ι ι ℤ) (V : Finset (ι → ℤ)) : Prop :=
  ∃ N : ℕ, ∀ i, N ≤ i → ∀ g, phi ρ V i g = 0

/-- P contains a G-fixed lattice point in its interior. -/
def HasFixedInteriorPoint (ρ : H →* Matrix ι ι ℤ) (V : Finset (ι → ℤ)) : Prop :=
  ∃ v₀ : ι → ℤ, (∀ g, ρ g *ᵥ v₀ = v₀) ∧ toReal v₀ ∈ intrinsicInterior ℝ (polytope V)

end Defs

/-- **Conjecture 12.4** (Stapledon, arXiv:1003.5875v3, page 37): if φ[t] is a polynomial and
h*_i = φ_i(1) > 0, then the trivial representation occurs in φ_i with non-zero multiplicity. -/
def Conjecture124 : Prop :=
  ∀ (H : Type) [Group H] [Fintype H] (ι : Type) [Fintype ι] [DecidableEq ι]
    (ρ : H →* Matrix ι ι ℤ) (ℓ : ι → ℤ) (V : Finset (ι → ℤ)),
    IsSetup ρ ℓ V → PhiIsPolynomial ρ V →
    ∀ i, 0 < phi ρ V i 1 → trivialMult ρ V i ≠ 0

/-- **Conjecture 12.4 in the special case** that P contains a G-fixed lattice point in its
interior (Stapledon, page 37). -/
def Conjecture124Fixed : Prop :=
  ∀ (H : Type) [Group H] [Fintype H] (ι : Type) [Fintype ι] [DecidableEq ι]
    (ρ : H →* Matrix ι ι ℤ) (ℓ : ι → ℤ) (V : Finset (ι → ℤ)),
    IsSetup ρ ℓ V → HasFixedInteriorPoint ρ V → PhiIsPolynomial ρ V →
    ∀ i, 0 < phi ρ V i 1 → trivialMult ρ V i ≠ 0

theorem Conjecture124.fixed (h : Conjecture124) : Conjecture124Fixed := by
  intro H _ _ ι _ _ ρ ℓ V hs _ hp i hi
  exact h H ι ρ ℓ V hs hp i hi

end Stapledon124
