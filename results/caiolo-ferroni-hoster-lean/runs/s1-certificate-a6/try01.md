```lean
import Mathlib

namespace DualChowStage1

/-!
We take the product-lattice flag recurrence and the six hyperplane multiplicities
from the counterexample write-up as definitions. We likewise use the rank-five
specialization of Caiolo–Ferroni–Hoster, Theorem 4.9, to define the gamma triples.
We do not prove the matroid construction, the flag enumeration, or Theorem 4.9 here.
What is proved below is the exact evaluation of both discriminants from these
definitions at q = 17, and their negativity.
-/

def gaussian (q : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | d + 1, i + 1 => gaussian q d i + q ^ (i + 1) * gaussian q d (i + 1)

-- Recurse on the small lower index, not on the number of free points q^4.
def binom (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => binom n k * (n - k) / (k + 1)

/-- Ranks are listed in decreasing order, so `s` is the largest selected rank.
Out-of-range Gaussian and binomial factors are zero. -/
def productFlags (q : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | s :: rs, d, t =>
      ((List.range (s + 1)).map (fun i =>
        gaussian q d i * binom t (s - i) * productFlags q rs i (s - i))).sum

/-- Flag count for a decreasing list of distinct ranks from `{1,2,3,4}`. -/
def flags (q : ℕ) (ranks : List ℕ) : ℤ :=
  let m := q ^ 4
  match ranks with
  | 4 :: rs =>
      let b : ℤ := (q : ℤ) ^ 16
      let n (i : ℕ) : ℤ := gaussian q 8 i
      let a (d t : ℕ) : ℤ := productFlags q rs d t
      (n 4 - b) * a 4 0 +
        b * a 4 1 +
        ((m : ℤ) * n 3 - b * (gaussian q 4 3 : ℤ)) * a 3 1 +
        n 2 * (binom m 2 : ℤ) * a 2 2 +
        n 1 * (binom m 3 : ℤ) * a 1 3 +
        (binom m 4 : ℤ) * a 0 4
  | _ => (productFlags q ranks 8 m : ℤ)

/-- Inclusion-exclusion: keeping a rank contributes `+`, omitting it contributes `-`. -/
def alternatingSum : List ℕ → (List ℕ → ℤ) → ℤ
  | [], f => f []
  | r :: rs, f => alternatingSum rs (fun t => f (r :: t)) - alternatingSum rs f

def beta (q : ℕ) (ranks : List ℕ) : ℤ := alternatingSum ranks (flags q)

structure GammaCoeffs where
  g0 : ℤ
  g1 : ℤ
  g2 : ℤ

/-- For dual Chow, the omitted stable sets lie in `{1,2,3}`. -/
def dualChowGamma (q : ℕ) : GammaCoeffs :=
  ⟨beta q [4, 3, 2, 1],
   beta q [4, 3, 2] + beta q [4, 3, 1] + beta q [4, 2, 1],
   beta q [4, 2]⟩

/-- Right augmentation also permits the omitted sets `{4}`, `{1,4}`, `{2,4}`. -/
def dualRightAugmentedGamma (q : ℕ) : GammaCoeffs :=
  let g := dualChowGamma q
  ⟨g.g0, g.g1 + beta q [3, 2, 1], g.g2 + beta q [3, 2] + beta q [3, 1]⟩

def GammaCoeffs.discriminant (g : GammaCoeffs) : ℤ :=
  g.g1 ^ 2 - 4 * g.g0 * g.g2

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem dualChow_discriminant_17 :
    (dualChowGamma 17).discriminant =
      -11062769241414341239970603495681493737981374532130995 := by
  decide +kernel

theorem dualRightAugmented_discriminant_17 :
    (dualRightAugmentedGamma 17).discriminant =
      -11061733404916469626152098526056073213151599377977031 := by
  decide +kernel

theorem discriminants_negative_17 :
    (dualChowGamma 17).discriminant < 0 ∧
      (dualRightAugmentedGamma 17).discriminant < 0 := by
  rw [dualChow_discriminant_17, dualRightAugmented_discriminant_17]
  decide

end DualChowStage1

#print axioms DualChowStage1.dualChow_discriminant_17
#print axioms DualChowStage1.dualRightAugmented_discriminant_17
#print axioms DualChowStage1.discriminants_negative_17
```

Both gamma discriminants at `q = 17` equal the stated negative integers, as computed from the published flag-count formulas.
