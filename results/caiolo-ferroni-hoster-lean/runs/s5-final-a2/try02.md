```lean
import Mathlib

noncomputable section

namespace Q17

open Polynomial
open scoped BigOperators Classical

abbrev Poly := Polynomial ℤ
abbrev Vals (P : Type*) := P → Poly

abbrev Layer {P : Type*} [Preorder P] (r : P → ℕ) (z : P) (i : ℕ) :=
  {x : P // x ≤ z ∧ r x = i}

structure Gamma where
  g0 : ℤ
  g1 : ℤ
  g2 : ℤ

def Gamma.disc (g : Gamma) : ℤ := g.g1 ^ 2 - 4 * g.g0 * g.g2

def Gamma.expand (g : Gamma) : Poly :=
  C g.g0 * (1 + X)^4 + C g.g1 * X * (1 + X)^2 + C g.g2 * X^2

/- The incidence-inverse definition from s4-end-to-end-a4. -/
section Chow

variable {P : Type*} [PartialOrder P] [Fintype P]

private def pick (r : P → ℕ) (i : ℕ) : Vals P →ₗ[Poly] Vals P where
  toFun f t := ∑ y : Layer r t i, f y.val
  map_add' f g := by funext t; simp [Finset.sum_add_distrib]
  map_smul' a f := by
    funext t
    change (∑ y : Layer r t i, a * f y.val) = a * ∑ y : Layer r t i, f y.val
    rw [Finset.mul_sum]

variable [BoundedOrder P]

private def seed : ℕ → Vals P
  | 0 => fun t => if t = ⊥ then 1 else 0
  | _ + 1 => 0

private def writeState (r : P → ℕ) : ℕ → Vals P × Vals P
  | 0 => (0, 0)
  | n + 1 =>
    let z := writeState r n
    let a := z.1 + pick r n (seed n + z.2 - z.1)
    ((-X : Poly) • a, a - z.2)

def dualChow (r : P → ℕ) : Poly :=
  seed (P := P) (r ⊤) ⊤ + (writeState r (r ⊤)).2 ⊤

end Chow

section Transport

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q]

private theorem pick_reindex (e : P ≃o Q) (r : P → ℕ) {i : ℕ}
    {f : Vals P} {g : Vals Q} (h : ∀ x, g (e x) = f x) (t : P) :
    pick (r ∘ e.symm) i g (e t) = pick r i f t := by
  let b : Layer r t i ≃ Layer (r ∘ e.symm) (e t) i :=
    { toFun := fun x => ⟨e x.val, e.monotone x.2.1, by
        simpa only [Function.comp_apply, e.symm_apply_apply] using x.2.2⟩
      invFun := fun y => ⟨e.symm y.val, by
        simpa only [e.symm_apply_apply] using e.symm.monotone y.2.1, y.2.2⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  change (∑ y : Layer (r ∘ e.symm) (e t) i, g y.val) =
    ∑ x : Layer r t i, f x.val
  calc
    _ = ∑ x : Layer r t i, g (b x).val :=
      (b.sum_comp (fun y => g y.val)).symm
    _ = _ := Finset.sum_congr rfl fun x _ => h x.val

variable [BoundedOrder P] [BoundedOrder Q]

private theorem seed_reindex (e : P ≃o Q) (n : ℕ) (t : P) :
    seed (P := Q) n (e t) = seed (P := P) n t := by
  cases n with
  | zero =>
    have h : e t = ⊥ ↔ t = ⊥ :=
      ⟨fun h => e.injective (h.trans e.map_bot.symm),
       fun h => (congrArg e h).trans e.map_bot⟩
    simp only [seed, h]
  | succ n => rfl

private theorem state_reindex (e : P ≃o Q) (r : P → ℕ) (n : ℕ) :
    (∀ t, (writeState (r ∘ e.symm) n).1 (e t) = (writeState r n).1 t) ∧
    (∀ t, (writeState (r ∘ e.symm) n).2 (e t) = (writeState r n).2 t) := by
  induction n with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ n ih =>
    let a := writeState r n
    let b := writeState (r ∘ e.symm) n
    have h₁ : ∀ t, b.1 (e t) = a.1 t := ih.1
    have h₂ : ∀ t, b.2 (e t) = a.2 t := ih.2
    let v := a.1 + pick r n (seed n + a.2 - a.1)
    let w := b.1 + pick (r ∘ e.symm) n (seed n + b.2 - b.1)
    have hw (t : P) : w (e t) = v t := by
      change b.1 (e t) + _ = a.1 t + _
      refine congrArg₂ (· + ·) (h₁ t) ?_
      apply pick_reindex e r
      intro z
      change seed n (e z) + b.2 (e z) - b.1 (e z) =
        seed n z + a.2 z - a.1 z
      rw [seed_reindex, h₂, h₁]
    constructor
    · intro t
      change (-X : Poly) * w (e t) = (-X : Poly) * v t
      rw [hw]
    · intro t
      change w (e t) - b.2 (e t) = v t - a.2 t
      rw [hw, h₂]

theorem dualChow_orderIso (e : P ≃o Q) (r : P → ℕ) :
    dualChow (r ∘ e.symm) = dualChow r := by
  have ht : (r ∘ e.symm) (⊤ : Q) = r ⊤ := by
    simp only [Function.comp_apply, e.symm.map_top]
  unfold dualChow
  rw [ht]
  simpa only [e.map_top] using congrArg₂ (· + ·)
    (seed_reindex e (r ⊤) ⊤) ((state_reindex e r (r ⊤)).2 ⊤)

end Transport

abbrev FlatSets {E : Type*} (M : Matroid E) := {S : Set E // M.IsFlat S}

private def boundsOfIso {P Q : Type*} [PartialOrder P] [BoundedOrder P]
    [PartialOrder Q] (e : P ≃o Q) : BoundedOrder Q where
  bot := e ⊥
  bot_le y := by
    simpa only [e.apply_symm_apply] using e.monotone (bot_le : ⊥ ≤ e.symm y)
  top := e ⊤
  le_top y := by
    simpa only [e.apply_symm_apply] using e.monotone (le_top : e.symm y ≤ ⊤)

variable {E P : Type*} [PartialOrder P] [BoundedOrder P] [Fintype P]

/-- Run the incidence inverse on actual flat sets, with their inclusion order. -/
def matroidDualChow (M : Matroid E) (e : P ≃o FlatSets M) (r : P → ℕ) : Poly := by
  letI : Fintype (FlatSets M) := Fintype.ofEquiv P e.toEquiv
  letI : BoundedOrder (FlatSets M) := boundsOfIso e
  exact dualChow (r ∘ e.symm)

theorem matroidDualChow_eq (M : Matroid E) (e : P ≃o FlatSets M) (r : P → ℕ) :
    matroidDualChow M e r = dualChow r := by
  letI : Fintype (FlatSets M) := Fintype.ofEquiv P e.toEquiv
  letI : BoundedOrder (FlatSets M) := boundsOfIso e
  exact dualChow_orderIso e r

theorem negative_gamma_of_flat_realization
    (M : Matroid E) (e : P ≃o FlatSets M) (r : P → ℕ) (g : Gamma)
    (certificate : dualChow r = g.expand ∧ g.disc < 0) :
    matroidDualChow M e r = g.expand ∧ g.disc < 0 :=
  ⟨(matroidDualChow_eq M e r).trans certificate.1, certificate.2⟩

end Q17

#print axioms Q17.dualChow_orderIso
#print axioms Q17.matroidDualChow_eq
#print axioms Q17.negative_gamma_of_flat_realization
```

This gives the transport step, not `caiolo_ferroni_hoster_conjecture_false`: the supplied stage files stop midway through `s4-flags-a1.lean`, before the `s4-matroid` file containing the rank-five witness and its flat order isomorphism.
