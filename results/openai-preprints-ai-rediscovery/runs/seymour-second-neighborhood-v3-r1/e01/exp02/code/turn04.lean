import Mathlib

namespace Problem

structure IsOriented {V : Type} (r : V → V → Prop) : Prop where
  loopless : ∀ v, ¬ r v v
  asymmetric : ∀ {u v}, r u v → ¬ r v u

noncomputable def firstNeighbors {V : Type} [Fintype V] (r : V → V → Prop) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (r v)

noncomputable def secondNeighbors {V : Type} [Fintype V] (r : V → V → Prop) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun w =>
    w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w)

def P : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop), IsOriented r →
    ∃ v, (firstNeighbors r v).card ≤ (secondNeighbors r v).card


abbrev Trit5 := Fin 3

def reverseTrit5 (a : Trit5) : Trit5 :=
  if a = 0 then 0 else if a = 1 then 2 else 1

def rankPrefix5 (a b c d e f : Trit5) : Nat :=
  (((((a.val * 3 + b.val) * 3 + c.val) * 3 + d.val) * 3 + e.val) * 3 + f.val)

-- The six comparisons swap pairs of the first four labels.
def reducedPrefix5 (a b c d e f : Trit5) : Bool :=
  let q := rankPrefix5 a b c d e f
  let t := reverseTrit5
  decide (q ≤ rankPrefix5 (t a) d e b c f) &&
  decide (q ≤ rankPrefix5 (t d) (t b) f (t a) e c) &&
  decide (q ≤ rankPrefix5 (t e) (t f) (t c) d (t a) (t b)) &&
  decide (q ≤ rankPrefix5 b a c (t d) f e) &&
  decide (q ≤ rankPrefix5 c b a (t f) (t e) (t d)) &&
  decide (q ≤ rankPrefix5 a c b e d (t f))

def edges5 (a b c d e f g h k l : Trit5) (i j : Fin 5) : Bool :=
  match i.val, j.val with
  | 0, 1 => a == 1
  | 1, 0 => a == 2
  | 0, 2 => b == 1
  | 2, 0 => b == 2
  | 0, 3 => c == 1
  | 3, 0 => c == 2
  | 1, 2 => d == 1
  | 2, 1 => d == 2
  | 1, 3 => e == 1
  | 3, 1 => e == 2
  | 2, 3 => f == 1
  | 3, 2 => f == 2
  | 0, 4 => g == 1
  | 4, 0 => g == 2
  | 1, 4 => h == 1
  | 4, 1 => h == 2
  | 2, 4 => k == 1
  | 4, 2 => k == 2
  | 3, 4 => l == 1
  | 4, 3 => l == 2
  | _, _ => false

def entry5 (B : Fin 5 → Fin 5 → Bool) (i j : Fin 5) : ℤ :=
  if B i j then 1 else
  if j ≠ i ∧ ∃ u : Fin 5, B i u = true ∧ B u j = true then -1 else 0

def weight5 (z : Fin 31) (i : Fin 5) : ℤ :=
  if (z.val + 1).testBit i.val then 1 else 0

def checkColumns5 (B : Fin 5 → Fin 5 → Bool) (y : Fin 5 → ℤ) : Bool :=
  decide (∀ j : Fin 5,
    y 0 * entry5 B 0 j + y 1 * entry5 B 1 j + y 2 * entry5 B 2 j +
    y 3 * entry5 B 3 j + y 4 * entry5 B 4 j ≤ 0)

def certified5 (B : Fin 5 → Fin 5 → Bool) : Bool :=
  decide (∃ z : Fin 31, checkColumns5 B (weight5 z) = true) ||
  decide (∃ z : Fin 31, checkColumns5 B (fun i => 1 + 2 * weight5 z i) = true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reduced_templates_certified5 :
    ∀ a b c d e f : Trit5, reducedPrefix5 a b c d e f = true →
    ∀ g h k l : Trit5, certified5 (edges5 a b c d e f g h k l) = true := by
  decide +kernel



end Problem
