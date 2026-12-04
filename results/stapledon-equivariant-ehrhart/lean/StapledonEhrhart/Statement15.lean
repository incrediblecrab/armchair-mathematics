import StapledonEhrhart.Statement124

/-!
# Clarke and Kölbl's Conjecture 1.5 (arXiv:2412.06524v2), in Stapledon's fixed-interior-point case

Clarke and Kölbl, page 4: "Conjecture 1.5 ([22, Conjecture 12.4]). Let P be a G-invariant polytope.
Assume H*(P; G)[t] is an effective polynomial. If the coefficient of t^m in h*_P(t) is positive,
then the coefficient of t^m in H*(P; G)[t] contains the trivial representation with non-zero
multiplicity."

Their definitions (pages 5–7):
* Group setup (page 5): G ≤ GL_{n+1}(ℤ) is a finite subgroup, a ∈ ℤ^{n+1} is a primitive lattice
  point spanning a G-fixed line A, N = (A^⊥ ∩ ℤ^{n+1}) + ℤa has index d, and for a positive integer
  k, M = ((k/d) a + A^⊥) ∩ ℤ^{n+1} is the affine lattice at height k.
* Polytope setup (page 6): P ⊆ M_ℝ is G-invariant, χ_m is the permutation character of G on the
  lattice points of mP (χ₀ trivial), and EES_P[t] = Σ_m χ_m t^m = H*(P; G)[t] / det(I_{n+1} − tρ).
* Page 7: "If the coefficients of H*(P; G) are eventually zero, then we call it the equivariant
  H*-polynomial of P."
* Definition 2.5 (page 7): "An element of R(G) is effective if it is a representation, or in other
  words, it can be expressed as a non-negative integer sum of irreducible representations. We say
  that the H*-series H* = Σ_{m≥0} H*_m t^m is effective if H*_m is a effective for each m ≥ 0."

The formal version reuses the definitions of `StapledonEhrhart/Statement.lean` and
`StapledonEhrhart/Statement124.lean`: H*_m(g) is `phi ρ V m g`, the t^m coefficient of
(Σ_m χ_mP(g) t^m) · det(I − ρ(g) t); "polynomial" is `PhiIsPolynomial`; h*_m = H*_m(1) (H* at the
identity is Ehrhart's h*-polynomial, since det(I − t · I) = (1 − t)^{n+1}); and the multiplicity of
the trivial representation in H*_m is `trivialMult` = (1/|G|) Σ_g H*_m(g).

* Effective (`PhiIsEffective`): every H*_m is the character of a finite-dimensional complex
  representation (`IsCharacter`). Characters determine representations, and a virtual character
  is a non-negative integer sum of irreducible characters exactly when it is the character of a
  representation (the zero representation for the zero character), so this is Definition 2.5. For
  G = C₂ it says that both multiplicities (H*_m(1) ± H*_m(σ))/2 are non-negative integers.
* The group setup. The lattice is ℤ^ι and G is a finite group H acting through ρ : H →* Matrix ι ι ℤ.
  Clarke and Kölbl's G is a subgroup of GL_{n+1}(ℤ), so ρ is required to be injective (then ρ(H) ≅ H
  and characters correspond). The setup of `IsSetup` (Stapledon's §4) has a G-invariant height
  v ↦ ℓ ⬝ᵥ v with P = conv V at height 1. We also require ℓ itself to be fixed by every ρ(g). Then
  a = ℓ is a G-fixed lattice point, primitive because ℓ ⬝ᵥ u = 1 for a vertex u, A^⊥ is ker ℓ for the
  standard inner product, and d = [ℤ^{n+1} : N] = a ⬝ᵥ a (v ↦ a ⬝ᵥ v maps ℤ^{n+1} onto ℤ with kernel in
  N and maps N onto (a ⬝ᵥ a)ℤ). So (1/d) a + A^⊥ is the hyperplane ℓ ⬝ᵥ v = 1, and P lies in Clarke and
  Kölbl's M_ℝ with k = 1. Their χ_m and det(I_{n+1} − tρ) are then ours.
* P is a full-dimensional lattice polytope (`IsSetup`); Clarke and Kölbl allow any polytope at any
  height k. These hypotheses only restrict the instances, so the formal statement is weaker than
  theirs and refuting it refutes Conjecture 1.5 in this case.
* The fixed interior point (`HasFixedInteriorPoint`) is Stapledon's special case of Conjecture 12.4
  (arXiv:1003.5875v3, page 37): "the special case when P contains a G-fixed lattice point in its
  interior".

Conjecture 1.5 as printed, without the interior point, was already false: Clarke and Kölbl's own
Example 1.6 (the hypersimplex Δ_{2,n} under Sₙ, n ≥ 4) and Stapledon's Example 4.35
(arXiv:2311.17273v3) have an effective H*-polynomial, h*₁ > 0 and no trivial representation in H*₁.
Neither has an interior lattice point. `Conjecture15` below is the printed statement in the same
formal setting, and `Conjecture15.fixed` reduces the special case to it. `Conjecture124Fixed.to15`
shows that the special case of Clarke and Kölbl's version follows from that of Stapledon's.
-/

namespace Stapledon15

open Stapledon122 (toReal polytope phi IsSetup IsCharacter)
open Stapledon124 (trivialMult PhiIsPolynomial HasFixedInteriorPoint Conjecture124Fixed)
open Matrix

/-- H*(P; G)[t] is effective (Definition 2.5): every coefficient H*_m is the character of a
representation. -/
def PhiIsEffective {H : Type} [Group H] {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : H →* Matrix ι ι ℤ) (V : Finset (ι → ℤ)) : Prop :=
  ∀ m, IsCharacter (fun g => (phi ρ V m g : ℂ))

/-- **Conjecture 1.5** (Clarke–Kölbl, arXiv:2412.06524v2, page 4) in the formal setting: a faithful
action fixing the height vector, an invariant full-dimensional lattice polytope at height 1, and
H* an effective polynomial; then h*_m > 0 forces the trivial representation into H*_m. -/
def Conjecture15 : Prop :=
  ∀ (H : Type) [Group H] [Fintype H] (ι : Type) [Fintype ι] [DecidableEq ι]
    (ρ : H →* Matrix ι ι ℤ) (ℓ : ι → ℤ) (V : Finset (ι → ℤ)),
    Function.Injective ρ → (∀ g, ρ g *ᵥ ℓ = ℓ) → IsSetup ρ ℓ V →
    PhiIsPolynomial ρ V → PhiIsEffective ρ V →
    ∀ m, 0 < phi ρ V m 1 → trivialMult ρ V m ≠ 0

/-- **Conjecture 1.5 in Stapledon's special case** that P contains a G-fixed lattice point in its
interior (arXiv:1003.5875v3, page 37). -/
def Conjecture15Fixed : Prop :=
  ∀ (H : Type) [Group H] [Fintype H] (ι : Type) [Fintype ι] [DecidableEq ι]
    (ρ : H →* Matrix ι ι ℤ) (ℓ : ι → ℤ) (V : Finset (ι → ℤ)),
    Function.Injective ρ → (∀ g, ρ g *ᵥ ℓ = ℓ) → IsSetup ρ ℓ V →
    HasFixedInteriorPoint ρ V → PhiIsPolynomial ρ V → PhiIsEffective ρ V →
    ∀ m, 0 < phi ρ V m 1 → trivialMult ρ V m ≠ 0

theorem Conjecture15.fixed (h : Conjecture15) : Conjecture15Fixed := by
  intro H _ _ ι _ _ ρ ℓ V hi hℓ hs _ hp he m hm
  exact h H ι ρ ℓ V hi hℓ hs hp he m hm

/-- Clarke and Kölbl's version has more hypotheses than Stapledon's, so Stapledon's special case
implies theirs; a refutation of `Conjecture15Fixed` is the stronger result. -/
theorem _root_.Stapledon124.Conjecture124Fixed.to15 (h : Conjecture124Fixed) :
    Conjecture15Fixed := by
  intro H _ _ ι _ _ ρ ℓ V _ _ hs hf hp _ m hm
  exact h H ι ρ ℓ V hs hf hp m hm

end Stapledon15
