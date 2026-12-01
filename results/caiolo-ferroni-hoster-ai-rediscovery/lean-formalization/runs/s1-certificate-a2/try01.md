```lean
import Mathlib

namespace DualChowFlags

/-
Inputs taken as definitions from the write-up: the product-lattice flag
recursion, the change in hyperplane counts under coalescence, and the
rank-five gamma formulas from Caiolo–Ferroni–Hoster Theorem 4.9.

The theorems below prove the exact discriminant values and their signs
from those definitions. They do not reconstruct the matroid or prove
that its flags have the stated counts.
-/

def gaussian (q : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | d + 1, i + 1 =>
      gaussian q d i + q ^ (i + 1) * gaussian q d (i + 1)

/-- The falling-factorial formula avoids recursion on the large upper index. -/
def binom (n k : ℕ) : ℕ :=
  n.descFactorial k / k.factorial

/-- `productFlags q ranks d t` counts flags in `D_{d,t}`.
Ranks are listed in decreasing order, so `r` is the largest selected rank. -/
def productFlags (q : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | r :: rs, d, t =>
      ((List.range (r + 1)).map fun i =>
        gaussian q d i * binom t (r - i) * productFlags q rs i (r - i)).sum

def flagCount (q : ℕ) (ranks : List ℕ) : ℤ :=
  let base : ℤ := productFlags q ranks 8 (q ^ 4)
  match ranks with
  | 4 :: rs =>
      -- Each block adds one truncated (4,1) hyperplane and removes
      -- one (4,0) hyperplane and [4 choose 3]_q hyperplanes of type (3,1).
      let a (d t : ℕ) : ℤ := productFlags q rs d t
      base + (q : ℤ) ^ 16 *
        (a 4 1 - a 4 0 - (gaussian q 4 3 : ℤ) * a 3 1)
  | _ => base

def flagH (q : ℕ) (ranks : List ℕ) : ℤ :=
  (ranks.sublists.map fun t =>
    (-1 : ℤ) ^ (ranks.length - t.length) * flagCount q t).sum

structure Gamma where
  g0 : ℤ
  g1 : ℤ
  g2 : ℤ

def dualChowGamma (q : ℕ) : Gamma :=
  let h := flagH q
  { g0 := h [4, 3, 2, 1]
    g1 := h [4, 3, 2] + h [4, 3, 1] + h [4, 2, 1]
    g2 := h [4, 2] }

def dualRightAugmentedGamma (q : ℕ) : Gamma :=
  let g := dualChowGamma q
  let h := flagH q
  -- The additional stable omitted sets are {4}, {1,4}, and {2,4}.
  { g0 := g.g0
    g1 := g.g1 + h [3, 2, 1]
    g2 := g.g2 + h [3, 2] + h [3, 1] }

def Gamma.discriminant (g : Gamma) : ℤ :=
  g.g1 ^ 2 - 4 * g.g0 * g.g2

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem dualChow_disc_at_17 :
    (dualChowGamma 17).discriminant =
      -11062769241414341239970603495681493737981374532130995 := by
  decide +kernel

theorem dualRightAugmented_disc_at_17 :
    (dualRightAugmentedGamma 17).discriminant =
      -11061733404916469626152098526056073213151599377977031 := by
  decide +kernel

theorem discriminants_neg_at_17 :
    (dualChowGamma 17).discriminant < 0 ∧
      (dualRightAugmentedGamma 17).discriminant < 0 := by
  rw [dualChow_disc_at_17, dualRightAugmented_disc_at_17]
  decide

end DualChowFlags

#print axioms DualChowFlags.dualChow_disc_at_17
#print axioms DualChowFlags.dualRightAugmented_disc_at_17
#print axioms DualChowFlags.discriminants_neg_at_17
```

From the stated flag counts and gamma formulas, the file proves both exact discriminant values at `q = 17` and that each is strictly negative.
