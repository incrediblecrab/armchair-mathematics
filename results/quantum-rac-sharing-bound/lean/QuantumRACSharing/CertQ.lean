import Mathlib

/-!
# Exact rational endpoint checks for even 10 ≤ n ≤ 98 (layer L3, computable part)

For a rational `c ≥ (β + √n)/(2β²)` the interval `(β², n)` of `ℓ` is cut into the cells
`[max(k, β²), k + 1]`, `⌊β²⌋ ≤ k < n`. On a cell the smoothing level `c (n − ℓ²/n)` is bounded by its
tangent `c (n + (m² − 2mℓ)/n)` at the midpoint `m` (at `m = n` on the last cell), and the vertex value
is a convex function of `ℓ`, so the two endpoint inequalities
`Σ_j C(k, j) f_t(2j − k + w) ≤ 2ᵏ β` (with `w = ℓ − k`) suffice. Everything here is rational.
-/

namespace QuantumRAC

/-- `f_t(z)` over `ℚ`. -/
def smoothQ (t z : ℚ) : ℚ := |z| + (max (t - |z|) 0) ^ 2 / (2 * t)

/-- `rowFrom k r j c = [c, c (k − j)/(j + 1), …]` (`r` entries); from `c = C(k, j)` it lists
`C(k, j), …, C(k, j + r − 1)`. -/
def rowFrom (k : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | r + 1, j, c => c :: rowFrom k r (j + 1) (c * (k - j) / (j + 1))

/-- The binomial row `C(k, 0), …, C(k, k)`, computed without the exponential recursion of
`Nat.choose`. -/
def binomRow (k : ℕ) : List ℕ := rowFrom k (k + 1) 0 1

/-- `Σ_j C(k, j) f_t(2j − k + w)`. -/
def cellSum (k : ℕ) (t w : ℚ) : ℚ :=
  ((List.range (k + 1)).map fun j => ((binomRow k).getD j 0 : ℚ) * smoothQ t (2 * j - k + w)).sum

/-- `β_n = 2n C(n − 1, ⌊(n − 1)/2⌋) / 2ⁿ`, with the binomial from the fast row. -/
def betaQ (n : ℕ) : ℚ :=
  2 * n * (((binomRow (n - 1)).getD ((n - 1) / 2) 0 : ℕ) : ℚ) / 2 ^ n

/-- The tangent `c (n + (m² − 2 m ℓ)/n)` of `c (n − ℓ²/n)` at `m`. -/
def tangentQ (n : ℕ) (c m ℓ : ℚ) : ℚ := c * (n + (m ^ 2 - 2 * m * ℓ) / n)

/-- The two endpoint checks of cell `k`. -/
def cellOK (n : ℕ) (c b2 β : ℚ) (k : ℕ) : Bool :=
  if (k + 1 : ℚ) ≤ b2 then true else
    let l : ℚ := max k b2
    let r : ℚ := k + 1
    let m : ℚ := if k + 1 = n then n else (l + r) / 2
    decide (cellSum k (tangentQ n c m l) (l - k) ≤ 2 ^ k * β) &&
      decide (cellSum k (tangentQ n c m r) (r - k) ≤ 2 ^ k * β)

/-- All cells of size `n`, and `c ≥ (β + √n)/(2β²)` in the squared form
`2β²c − β ≥ 0` and `(2β²c − β)² ≥ n`. -/
def certOK (n : ℕ) (c : ℚ) : Bool :=
  let β := betaQ n
  let b2 := β ^ 2
  decide (0 ≤ 2 * b2 * c - β) && decide ((n : ℚ) ≤ (2 * b2 * c - β) ^ 2) &&
    (List.range n).all (cellOK n c b2 β)

end QuantumRAC
