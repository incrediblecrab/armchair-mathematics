```lean
import Mathlib

namespace DualChowCertificate

/-!
We take the product-lattice flag recurrence, the six hyperplane multiplicities,
and the rank-five specialization of CFH Theorem 4.9 from the write-up as
definitions. Ranks in a flag are listed in decreasing order, largest first.

What is proved here is the exact evaluation of both discriminants at `q = 17`
and their negativity. The matroid construction and the general gamma identity
are not reproved.
-/

def gaussian (q : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | d + 1, i + 1 => gaussian q d i + q ^ (i + 1) * gaussian q d (i + 1)

-- The falling-factorial formula only needs products of length at most four.
def binom (n k : ℕ) : ℕ :=
  n.descFactorial k / k.factorial

def productFlags (q : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | s :: rs, d, t =>
      ((List.range (s + 1)).map fun i =>
        gaussian q d i * binom t (s - i) * productFlags q rs i (s - i)).sum

def flagCount (q : ℕ) (ranks : List ℕ) : ℤ :=
  let m := q ^ 4
  match ranks with
  | 4 :: rs =>
      let b : ℤ := (q : ℤ) ^ 16
      let N (i : ℕ) : ℤ := gaussian q 8 i
      let C (k : ℕ) : ℤ := binom m k
      let A (d t : ℕ) : ℤ := productFlags q rs d t
      (N 4 - b) * A 4 0 +
        b * A 4 1 +
        ((m : ℤ) * N 3 - b * (gaussian q 4 3 : ℤ)) * A 3 1 +
        N 2 * C 2 * A 2 2 +
        N 1 * C 3 * A 1 3 +
        C 4 * A 0 4
  | _ => (productFlags q ranks 8 m : ℤ)

-- Keeping a rank has sign +1; omitting it contributes a factor of -1.
def inclusionExclusion : List ℕ → (List ℕ → ℤ) → ℤ
  | [], f => f []
  | s :: rs, f =>
      inclusionExclusion rs (fun t => f (s :: t)) - inclusionExclusion rs f

def beta (q : ℕ) (ranks : List ℕ) : ℤ :=
  inclusionExclusion ranks (flagCount q)

structure GammaCoeffs where
  gamma0 : ℤ
  gamma1 : ℤ
  gamma2 : ℤ

def dualChowGamma (q : ℕ) : GammaCoeffs where
  gamma0 := beta q [4, 3, 2, 1]
  gamma1 := beta q [4, 3, 2] + beta q [4, 3, 1] + beta q [4, 2, 1]
  gamma2 := beta q [4, 2]

-- The augmented formula also allows the omitted stable sets {4}, {1,4}, {2,4}.
def dualRightAugmentedGamma (q : ℕ) : GammaCoeffs :=
  let g := dualChowGamma q
  { gamma0 := g.gamma0
    gamma1 := g.gamma1 + beta q [3, 2, 1]
    gamma2 := g.gamma2 + beta q [3, 2] + beta q [3, 1] }

def GammaCoeffs.discriminant (g : GammaCoeffs) : ℤ :=
  g.gamma1 ^ 2 - 4 * g.gamma0 * g.gamma2

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem dualChow_discriminant_17 :
    (dualChowGamma 17).discriminant =
      -11062769241414341239970603495681493737981374532130995 := by
  decide

theorem dualRightAugmented_discriminant_17 :
    (dualRightAugmentedGamma 17).discriminant =
      -11061733404916469626152098526056073213151599377977031 := by
  decide

theorem discriminants_neg_17 :
    (dualChowGamma 17).discriminant < 0 ∧
      (dualRightAugmentedGamma 17).discriminant < 0 := by
  rw [dualChow_discriminant_17, dualRightAugmented_discriminant_17]
  decide

end DualChowCertificate

#print axioms DualChowCertificate.dualChow_discriminant_17
#print axioms DualChowCertificate.dualRightAugmented_discriminant_17
#print axioms DualChowCertificate.discriminants_neg_17
```

From the published flag counts and gamma formulas, both discriminants at `q = 17` equal the stated integers and are strictly negative.
