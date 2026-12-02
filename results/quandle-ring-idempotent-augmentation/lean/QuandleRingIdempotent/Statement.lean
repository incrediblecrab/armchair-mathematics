import Mathlib

/-!
# The statement: Elhamdadi–Nunez–Singh, Conjecture 6.2

Mohamed Elhamdadi, Brandon Nunez and Mahender Singh, *Enhancements of link colorings via
idempotents of quandle rings*, arXiv:2207.09257v1, page 15:

> Conjecture 6.2. Any non-zero idempotent of the integral quandle ring of a quandle has
> augmentation value 1.

Two formal statements are given. `Conjecture62` quantifies over Mathlib's `Quandle`;
`Conjecture62Paper` uses the paper's own right-handed quandle axioms (page 2) verbatim.
Both use the paper's product (page 3) and augmentation map (page 3).
-/

open Finsupp
open scoped Quandles

namespace ENS62

/-- The product of the quandle ring k[X] with k = ℤ (ENS, page 3):
"(∑ α_x e_x)(∑ β_y e_y) = ∑_{x,y ∈ X} α_x β_y e_{x∗y}". Elements of ℤ[X] are the finitely
supported functions `X →₀ ℤ`, with `single x a` standing for a·e_x. -/
noncomputable def mulOp {X : Type} (op : X → X → X) (u v : X →₀ ℤ) : X →₀ ℤ :=
  u.sum fun x a => v.sum fun y b => single (op x y) (a * b)

/-- The augmentation map (ENS, page 3): ε(∑ α_x e_x) = ∑ α_x. -/
noncomputable def aug {X : Type} (u : X →₀ ℤ) : ℤ :=
  u.sum fun _ a => a

/-- The paper's operation written with Mathlib's quandles. ENS (page 2) use right quandles:
S_y(x) = x ∗ y is an automorphism fixing y. Mathlib's `Quandle` is left-handed: `y ◃ ·` is
an automorphism (`Shelf.self_distrib`, `Rack.invAct`) fixing `y` (`Quandle.fix`). So the
paper's S_y is Mathlib's `(y ◃ ·)`, and x ∗ y = y ◃ x. For `Quandle.Conj G`,
`y ◃ x = y * x * y⁻¹`, which is the paper's Conj(G): x ∗ y = y x y⁻¹. -/
def star {Q : Type} [Quandle Q] (x y : Q) : Q := y ◃ x

/-- The product of the integral quandle ring ℤ[Q] of a Mathlib quandle: e_x · e_y = e_{x ∗ y}. -/
noncomputable def qmul {Q : Type} [Quandle Q] (u v : Q →₀ ℤ) : Q →₀ ℤ :=
  mulOp star u v

/-- **Conjecture 6.2** (ENS, page 15), over Mathlib's `Quandle`: every non-zero `u` in ℤ[Q] with
u·u = u (ENS, page 3: "A non-zero element u ∈ k[X] is called an idempotent if u² = u")
has ε(u) = 1. -/
def Conjecture62 : Prop :=
  ∀ (Q : Type) [Quandle Q] (u : Q →₀ ℤ), u ≠ 0 → qmul u u = u → aug u = 1

/-- The paper's own definition (page 2): "A quandle is a non-empty set X with a binary operation
∗ such that each map S_y : X → X, given by S_y(x) = x ∗ y for x ∈ X, is an automorphism of X
fixing y." That S_y is a homomorphism is (x ∗ w) ∗ y = (x ∗ y) ∗ (w ∗ y). -/
structure IsPaperQuandle {X : Type} (op : X → X → X) : Prop where
  nonempty : Nonempty X
  bijective : ∀ y, Function.Bijective fun x => op x y
  hom : ∀ x w y, op (op x w) y = op (op x y) (op w y)
  fixes : ∀ y, op y y = y

/-- **Conjecture 6.2**, stated with the paper's own quandle axioms and product. -/
def Conjecture62Paper : Prop :=
  ∀ (X : Type) (op : X → X → X), IsPaperQuandle op →
    ∀ u : X →₀ ℤ, u ≠ 0 → mulOp op u u = u → aug u = 1

end ENS62
