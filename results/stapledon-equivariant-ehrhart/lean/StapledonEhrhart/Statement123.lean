import StapledonEhrhart.Statement

/-!
# Stapledon's Conjecture 12.3 (arXiv:1003.5875v3), stated from the definitions

Stapledon, §4 (page 11): "Let G be a finite group acting linearly on a lattice M′ = M ⊕ ℤ of rank
d + 1 such that the projection M′ → ℤ is equivariant with respect to the trivial action of G on ℤ.
Let P ⊆ M_ℝ × 1 be a G-invariant, d-dimensional lattice polytope." Page 15 (§6) defines φ[t] by
  Σ_{m ≥ 0} χ_mP t^m = φ[t] / ((1 − t) det(I − ρt))  in R(G)[[t]],
where χ_mP is the permutation character of G on the lattice points of mP (trivial for m = 0).
Lemma 6.3 (page 16): "For any g in G, φ[t](g) is a rational function in t that is regular at
t = 1." Page 17 calls the resulting class function φ[1] ("the rational class function φ[1]").
Page 37: "If φ[t] is not a polynomial, then one can still define a rational character φ[1]
(Lemma 6.3). We conjecture that φ[1] in fact takes (non-negative) integer values (cf. Proposition
6.4). Conjecture 12.3. For any g in G, φ[1](g) = dim(P_g)! vol(P_g) det(I − ρ(g))_{(M^g)^⊥} /
ind(P_g) is a non-negative integer."

The displayed equality is Stapledon's Proposition 6.4 (page 17, proved there); the conjectured
content is that φ[1](g) is a non-negative integer. The formal statement below says exactly that,
with φ[1](g) defined from φ[t] itself, so it needs neither vol, ind nor (M^g)^⊥. Proposition 6.4 is
not formalized here, so the integrality of the displayed expression follows from this statement
only together with the paper's proof of Proposition 6.4.

The setting, χ_mP and φ[t] are those of Conjecture 12.2 in `StapledonEhrhart/Statement.lean`,
imported rather than redefined (`IsSetup`, `ehrhartSeries`, `phiSeries`):
* M′ = ℤ^ι, G acts by ρ : G →* Matrix ι ι ℤ, the height is v ↦ ℓ ⬝ᵥ v with ℓ fixed by G, and
  P = conv V for a finite G-stable set V of lattice points at height 1 spanning ℝ^ι (this is
  "d-dimensional" with d = |ι| − 1, as V lies in a hyperplane missing 0).
* χ_mP(g) = number of lattice points of mP fixed by ρ(g).
* (1 − t) det(I − ρ_M(g) t) = det(I − ρ(g) t) = `(ρ g).charpolyRev`, since M′/M ≅ ℤ with trivial
  action (a written argument, not proved in Lean); the denominator has constant term 1, so
  φ[t](g) = (Σ_m χ_mP(g) t^m) · det(I − ρ(g) t).
* An empty ι with V = ∅ also satisfies `IsSetup`. That instance lies outside the paper (d = −1);
  there φ[t] = 0 and the conclusion holds trivially.

φ[1](g): a power series φ "is a rational function regular at t = 1 with value c there" when
φ · q = p for integer polynomials p, q with q(1) ≠ 0 and p(1) = c · q(1) (`HasValueAt1`). The value
does not depend on the choice of p and q (`HasValueAt1.unique`). Lemma 6.3 says such p, q exist;
the formal conjecture asks for them together with a natural number c, so it also contains
Lemma 6.3 (a stronger conclusion, hence a faithful-or-stronger statement).

The proof is `Stapledon123.conjecture123` in `StapledonEhrhart/Main123.lean`.
-/

namespace Stapledon123

open Finset Matrix Polynomial
open scoped Pointwise
open Stapledon122 (toReal polytope fixedLatticePoints ehrhartSeries phiSeries IsSetup)

/-- The power series `φ` is a rational function regular at `t = 1` whose value there is `c`. -/
def HasValueAt1 (φ : PowerSeries ℤ) (c : ℚ) : Prop :=
  ∃ p q : ℤ[X], q.eval 1 ≠ 0 ∧ φ * (q : PowerSeries ℤ) = (p : PowerSeries ℤ) ∧
    ((p.eval 1 : ℤ) : ℚ) = c * ((q.eval 1 : ℤ) : ℚ)

/-- The value at `t = 1` is well defined: it does not depend on the choice of `p` and `q`. -/
theorem HasValueAt1.unique {φ : PowerSeries ℤ} {c c' : ℚ} (h : HasValueAt1 φ c)
    (h' : HasValueAt1 φ c') : c = c' := by
  obtain ⟨p, q, hq, hφ, hc⟩ := h
  obtain ⟨p', q', hq', hφ', hc'⟩ := h'
  have hpoly : p * q' = p' * q := by
    have : ((p * q' : ℤ[X]) : PowerSeries ℤ) = ((p' * q : ℤ[X]) : PowerSeries ℤ) := by
      rw [Polynomial.coe_mul, Polynomial.coe_mul, ← hφ, ← hφ']
      ring
    exact Polynomial.coe_inj.mp this
  have hev := congrArg (fun f : ℤ[X] => ((f.eval 1 : ℤ) : ℚ)) hpoly
  simp only [Polynomial.eval_mul, Int.cast_mul] at hev
  rw [hc, hc'] at hev
  have hq0 : ((q.eval 1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hq
  have hq0' : ((q'.eval 1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hq'
  have : (c - c') * (((q.eval 1 : ℤ) : ℚ) * ((q'.eval 1 : ℤ) : ℚ)) = 0 := by linear_combination hev
  rcases mul_eq_zero.mp this with h0 | h0
  · linarith
  · exact absurd h0 (mul_ne_zero hq0 hq0')

/-- **Conjecture 12.3** (Stapledon, arXiv:1003.5875v3, page 37): in the setting of §4, for every
`g ∈ G` the value φ[1](g) of the rational function φ[t](g) at `t = 1` is a non-negative integer. -/
def Conjecture123 : Prop :=
  ∀ (H : Type) [Group H] [Fintype H] (ι : Type) [Fintype ι] [DecidableEq ι]
    (ρ : H →* Matrix ι ι ℤ) (ℓ : ι → ℤ) (V : Finset (ι → ℤ)),
    IsSetup ρ ℓ V → ∀ g : H, ∃ n : ℕ, HasValueAt1 (phiSeries ρ V g) n

end Stapledon123
