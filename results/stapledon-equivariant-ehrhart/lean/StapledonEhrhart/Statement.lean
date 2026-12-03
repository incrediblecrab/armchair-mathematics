import StapledonEhrhart.Obstruction

/-!
# Stapledon's Conjecture 12.2 (arXiv:1003.5875v3), stated in full

Stapledon, §4 (page 11): "Let G be a finite group acting linearly on a lattice M′ = M ⊕ ℤ of rank
d + 1 such that the projection M′ → ℤ is equivariant with respect to the trivial action of G on ℤ.
Let P ⊆ M_ℝ × 1 be a G-invariant, d-dimensional lattice polytope." With χ_mP the permutation
character of G on the lattice points of mP (the trivial character for m = 0, page 11), page 2
defines φ[t] = Σ_i φ_i t^i by
  Σ_{m ≥ 0} χ_mP t^m = φ[t] / ((1 − t) det[I − ρt])  in R(G)[[t]],
where ρ is the representation on M. Page 23: "We say that φ[t] is effective if all the virtual
representations φ_i are effective representations." Page 37: "Conjecture 12.2. If φ[t] is
effective, then φ[1] is a permutation representation."

The formal version:
* The lattice M′ is ℤ^ι for a finite type ι (every lattice of finite rank is isomorphic to one),
  and G acts through a homomorphism ρ : G →* Matrix ι ι ℤ.
* The height M′ → ℤ is v ↦ ℓ ⬝ᵥ v with ℓ fixed by G (`height_invariant`), so M = ker ℓ is
  G-stable, and P = conv V for a finite set V of lattice points at height 1 (`height_one`).
* P is G-invariant: G permutes V (`invariant`). Every G-invariant lattice polytope is presented
  this way, by its vertex set.
* P is d-dimensional with d = rank M = |ι| − 1: since V lies in the affine hyperplane ℓ = 1, which
  misses 0, this says exactly that V spans ℝ^ι (`full_dim`).
* χ_mP(g) is the number of lattice points of mP fixed by ρ(g) (a permutation character is the
  number of fixed points). `ehrhartSeries ρ V g` is Σ_m χ_mP(g) t^m.
* (1 − t) det(I − ρ_M(g) t) = det(I − ρ(g) t) for the action on M′, because M′/M ≅ ℤ with trivial
  action (page 10: M′_ℂ ≅ M_ℂ ⊕ ℂ). Mathlib's `Matrix.charpolyRev A` is det(1 − X • A). The
  denominator is a unit of ℤ[[t]] (constant term 1), so φ[t](g) = (Σ_m χ_mP(g) t^m) · det(I − ρ(g) t)
  is the unique power series satisfying Stapledon's relation; `phi ρ V i g` is its t^i coefficient.
* Effective: every φ_i is the character of a finite-dimensional complex representation
  (`IsCharacter`).
* φ[1]: an effective φ[t] is a polynomial (page 23), and φ[1] = Σ_i φ_i (page 36). The formal
  statement takes any N beyond the degree and sums the φ_i for i < N. This adds a hypothesis, which
  only weakens the formal conjecture, so refuting it refutes Stapledon's.
* Permutation representation: φ[1] is the fixed-point count of a finite G-set
  (`IsPermutationCharacter`, in `StapledonEhrhart/Obstruction.lean`).
-/

namespace Stapledon122

open Finset Matrix
open scoped Pointwise

/-- `χ` is the character of a finite-dimensional complex representation of `H`. -/
def IsCharacter {H : Type} [Group H] (χ : H → ℂ) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
    (r : Representation ℂ H W), ∀ h, LinearMap.trace ℂ W (r h) = χ h

section Statement
variable {H : Type} [Group H] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A lattice point of ℤ^ι as a point of ℝ^ι. -/
def toReal (v : ι → ℤ) : ι → ℝ := fun i => (v i : ℝ)

/-- The lattice polytope P = conv V ⊆ ℝ^ι. -/
def polytope (V : Finset (ι → ℤ)) : Set (ι → ℝ) :=
  convexHull ℝ (toReal '' (V : Set (ι → ℤ)))

/-- The lattice points of the dilate mP fixed by ρ(g). -/
def fixedLatticePoints (ρ : H →* Matrix ι ι ℤ) (V : Finset (ι → ℤ)) (g : H) (m : ℕ) :
    Set (ι → ℤ) :=
  {v | toReal v ∈ (m : ℝ) • polytope V ∧ ρ g *ᵥ v = v}

/-- Σ_{m ≥ 0} χ_mP(g) t^m. -/
noncomputable def ehrhartSeries (ρ : H →* Matrix ι ι ℤ) (V : Finset (ι → ℤ)) (g : H) :
    PowerSeries ℤ :=
  PowerSeries.mk fun m => ((fixedLatticePoints ρ V g m).ncard : ℤ)

/-- φ[t](g) = (Σ_m χ_mP(g) t^m) · det(I − ρ(g) t). -/
noncomputable def phiSeries (ρ : H →* Matrix ι ι ℤ) (V : Finset (ι → ℤ)) (g : H) :
    PowerSeries ℤ :=
  ehrhartSeries ρ V g * ((ρ g).charpolyRev : PowerSeries ℤ)

/-- φ_i(g), the coefficient of t^i in φ[t](g). -/
noncomputable def phi (ρ : H →* Matrix ι ι ℤ) (V : Finset (ι → ℤ)) (i : ℕ) (g : H) : ℤ :=
  PowerSeries.coeff i (phiSeries ρ V g)

/-- Stapledon's setting (§4): ρ acts on M′ = ℤ^ι preserving the height ℓ, P = conv V lies at
height 1, is G-invariant, and has dimension rank M = |ι| − 1. -/
structure IsSetup (ρ : H →* Matrix ι ι ℤ) (ℓ : ι → ℤ) (V : Finset (ι → ℤ)) : Prop where
  height_invariant : ∀ g v, ℓ ⬝ᵥ (ρ g *ᵥ v) = ℓ ⬝ᵥ v
  height_one : ∀ u ∈ V, ℓ ⬝ᵥ u = 1
  invariant : ∀ g, ∀ u ∈ V, ρ g *ᵥ u ∈ V
  full_dim : Submodule.span ℝ (toReal '' (V : Set (ι → ℤ))) = ⊤

end Statement

/-- **Conjecture 12.2** (Stapledon, arXiv:1003.5875v3, page 37): for every finite group acting
on a lattice and every invariant lattice polytope as in §4, if φ[t] is effective then φ[1] is a
permutation representation. -/
def Conjecture122 : Prop :=
  ∀ (H : Type) [Group H] [Fintype H] (ι : Type) [Fintype ι] [DecidableEq ι]
    (ρ : H →* Matrix ι ι ℤ) (ℓ : ι → ℤ) (V : Finset (ι → ℤ)),
    IsSetup ρ ℓ V →
    (∀ i, IsCharacter (fun g => (phi ρ V i g : ℂ))) →
    ∀ N : ℕ, (∀ i, N ≤ i → ∀ g, phi ρ V i g = 0) →
    IsPermutationCharacter (fun g => ∑ i ∈ range N, phi ρ V i g)

end Stapledon122
