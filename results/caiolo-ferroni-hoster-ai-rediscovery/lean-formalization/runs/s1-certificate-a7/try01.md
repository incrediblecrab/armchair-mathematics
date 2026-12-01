```lean
import Mathlib

/-!
The Gaussian recurrence, product-lattice flag recurrence, and hyperplane
multiplicities below are inputs from the counterexample write-up. Rank lists
are in decreasing order, so their head is the largest selected rank.

The two gamma triples are defined by flag inclusion-exclusion and the rank-five
specialization of Caiolo–Ferroni–Hoster, Theorem 4.9. This file proves the exact
discriminant evaluations and their signs, not the matroid construction or the
flag-count and gamma formulas themselves.
-/

namespace DualChowCertificate

private def gaussian (q : ℕ) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | d + 1, i + 1 =>
      gaussian q d i + (q : ℤ) ^ (i + 1) * gaussian q d (i + 1)

private def binom (n k : ℕ) : ℤ :=
  Int.ofNat (n.descFactorial k / k.factorial)

private def productFlags (q : ℕ) : List ℕ → ℕ → ℕ → ℤ
  | [], _, _ => 1
  | s :: rest, d, t =>
      -- Terms with i > d or s - i > t have a zero counting factor.
      ((List.range (s + 1)).map fun i =>
        gaussian q d i * binom t (s - i) *
          productFlags q rest i (s - i)).sum

private def flags (q : ℕ) (ranks : List ℕ) : ℤ :=
  let m := q ^ 4
  match ranks with
  | 4 :: rest =>
      let b := (q : ℤ) ^ 16
      let n := gaussian q 8
      let a := productFlags q rest
      (n 4 - b) * a 4 0 +
        b * a 4 1 +
        ((m : ℤ) * n 3 - b * gaussian q 4 3) * a 3 1 +
        n 2 * binom m 2 * a 2 2 +
        n 1 * binom m 3 * a 1 3 +
        binom m 4 * a 0 4
  | _ => productFlags q ranks 8 m

private def beta (q : ℕ) (ranks : List ℕ) : ℤ :=
  (ranks.sublists.map fun t =>
    (-1 : ℤ) ^ (ranks.length - t.length) * flags q t).sum

structure GammaCoeffs where
  g0 : ℤ
  g1 : ℤ
  g2 : ℤ

def dualChowGamma (q : ℕ) : GammaCoeffs :=
  let h := beta q
  ⟨h [4, 3, 2, 1],
   h [4, 3, 2] + h [4, 3, 1] + h [4, 2, 1],
   h [4, 2]⟩

def dualRightAugmentedGamma (q : ℕ) : GammaCoeffs :=
  let g := dualChowGamma q
  let h := beta q
  -- Augmentation also permits the stable sets {4}, {1,4}, and {2,4}.
  ⟨g.g0, g.g1 + h [3, 2, 1], g.g2 + h [3, 2] + h [3, 1]⟩

def GammaCoeffs.discriminant (g : GammaCoeffs) : ℤ :=
  g.g1 ^ 2 - 4 * g.g0 * g.g2

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem dualChow_discriminant_17 :
    (dualChowGamma 17).discriminant =
      -11062769241414341239970603495681493737981374532130995 := by
  decide +kernel

theorem dualRightAugmented_discriminant_17 :
    (dualRightAugmentedGamma 17).discriminant =
      -11061733404916469626152098526056073213151599377977031 := by
  decide +kernel

theorem discriminants_neg_17 :
    (dualChowGamma 17).discriminant < 0 ∧
      (dualRightAugmentedGamma 17).discriminant < 0 := by
  rw [dualChow_discriminant_17, dualRightAugmented_discriminant_17] <;> decide

end DualChowCertificate

#print axioms DualChowCertificate.dualChow_discriminant_17
#print axioms DualChowCertificate.dualRightAugmented_discriminant_17
#print axioms DualChowCertificate.discriminants_neg_17
```

At \(q=17\), the flag-count formulas give exactly the two stated gamma discriminants, and both are strictly negative.
