import Mathlib

open scoped BigOperators

namespace Problem

abbrev Cube (ι : Type*) := ι → Bool

def sign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

noncomputable def character {ι : Type*} (s : Finset ι) (x : Cube ι) : ℝ :=
  ∏ i ∈ s, sign (x i)

noncomputable def fourierCoeff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) : ℝ := by
  classical
  exact average (fun x => f x * character s x)

noncomputable def fourierDegree {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Finset ι => fourierCoeff f s ≠ 0)).sup Finset.card

def IsBoolean {α : Type*} (f : α → ℝ) : Prop :=
  ∀ x, f x = -1 ∨ f x = 1

noncomputable def singletonSum {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℝ :=
  ∑ i, fourierCoeff f {i}

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ C * Real.sqrt (fourierDegree f)


namespace SquareExclusion

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

abbrev Tile := Bool × Bool × Bool × Bool

def sgn (b : Bool) : ℤ := if b then -1 else 1

def count (t : Tile) : ℕ :=
  t.1.toNat + t.2.1.toNat + t.2.2.1.toNat + t.2.2.2.toNat

def A (t : Tile) : ℤ :=
  sgn t.1 + sgn t.2.1 - sgn t.2.2.1 - sgn t.2.2.2

def B (t : Tile) : ℤ :=
  sgn t.1 - sgn t.2.1 + sgn t.2.2.1 - sgn t.2.2.2

def allowance (k : ℕ) : ℤ := if k = 0 ∨ k = 4 then 0 else 4

theorem tileFacts : ∀ t : Tile,
    |A t| + |B t| ≤ allowance (count t) ∧
    ((count t = 0 ∨ count t = 4) → A t = 0 ∧ B t = 0) ∧
    (count t = 1 → A t ≠ 0 ∧ B t ≠ 0) := by decide

def origBit (a b : Bool) (y : Fin 256) : Bool :=
  let v := y.val.testBit
  let hit :=
    ((b != a && v 0 != a && v 1 != a) && (v 2 != v 3 || v 2 != v 4)) ||
    ((v 2 != a && v 3 != a && v 4 != a) && (v 5 != v 6 || v 5 != v 7)) ||
    ((v 5 != a && v 6 != a && v 7 != a) && (b != v 0 || b != v 1))
  if hit then !a else a

def orig (y : Fin 256) : Tile :=
  (origBit false false y, origBit false true y,
   origBit true false y, origBit true true y)

theorem allowanceSum : (∑ y : Fin 256, allowance (count (orig y))) = 656 := by decide

theorem peripheralNumerators : ∀ i : Fin 8,
    (∑ y : Fin 256, (4 - 2 * (count (orig y) : ℤ)) * sgn (y.val.testBit i.val)) = 192 := by
  decide

def masks : Finset ℕ :=
  {15, 29, 45, 77, 141, 63, 95, 159, 111, 175, 207, 125, 189, 221, 237, 255}

def size (s : ℕ) : ℕ := ∑ i ∈ Finset.range 8, (s.testBit i).toNat

def chi (s : ℕ) (y : Fin 256) : ℤ :=
  ∏ i ∈ Finset.range 8, sgn (s.testBit i && y.val.testBit i)

def dual (y : Fin 256) : ℤ := ∑ s ∈ masks, chi s y

theorem masksLarge : ∀ s ∈ masks, 4 ≤ size s := by decide

theorem dualCertificate :
    dual 0 = 16 ∧ dual 255 = 16 ∧ count (orig 0) = 1 ∧
    ∀ y : Fin 256, y = 0 ∨ y = 255 ∨
      count (orig y) = 0 ∨ count (orig y) = 4 ∨ dual y = 0 := by
  decide

theorem strictBound {w d : ℝ} (hd : w ^ 2 + 4 ≤ d) :
    3 / 2 + 41 / 64 * w < Real.sqrt d := by
  have hd0 : 0 ≤ d := by nlinarith [sq_nonneg w]
  by_contra! h
  have hm := mul_self_le_mul_self (Real.sqrt_nonneg d) h
  nlinarith [Real.sq_sqrt hd0, sq_nonneg (24 * w - 41), sq_nonneg w]

end SquareExclusion



end Problem
