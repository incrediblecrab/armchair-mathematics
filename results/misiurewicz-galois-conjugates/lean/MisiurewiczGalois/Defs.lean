import Mathlib

/-!
# The unicritical correspondences and Definition 1.2 of arXiv:2612.19584v1

Source: G. Morales and C. Siqueira, "Misiurewicz points of algebraic correspondences: existence, arithmetic and transversality", arXiv:2612.19584v1, Section 1.1 and Section 4.2.

For integers `p > q ≥ 1` the correspondence `f_c` sends `z` to every `w` with `(w - c)^q = z^p` (paper, (1.1)); "we say that w is an image of z". "A sequence of points z_i for which z_{i+1} is an image of z_i is a forward orbit of the correspondence. The orbit is bounded if its points belong to a compact subset of the plane." Definition 1.2: "A parameter a ∈ ℂ is a Misiurewicz point if, under the correspondence f_a, the critical point 0 has exactly one bounded forward orbit and this orbit is strictly preperiodic: it is eventually periodic, but not periodic." A Galois conjugate of `a` is (Section 4.2) "a root of the minimal polynomial of a over ℚ"; the theorems state it as `IsIntegral ℚ a` and `aeval a' (minpoly ℚ a) = 0`.

The definitions below were fixed before any proof was written. They are byte-identical to the definition block of the two single files that were reviewed and compiled first (see the folder's README); the proof modules import them unchanged.
-/

namespace Misiurewicz


/-- `w` is an image of `z` under the correspondence `(w - c)^q = z^p` (paper, (1.1)). -/
def IsImage (p q : ℕ) (c z w : ℂ) : Prop := (w - c) ^ q = z ^ p

/-- A forward orbit of the critical point `0` under `f_c`: it starts at `0` and each term is an image of the previous one. -/
def IsCriticalOrbit (p q : ℕ) (c : ℂ) (u : ℕ → ℂ) : Prop :=
  u 0 = 0 ∧ ∀ n, IsImage p q c (u n) (u (n + 1))

/-- Bounded: all points lie in a compact subset of ℂ, equivalently in some closed disk about 0. -/
def OrbitBounded (u : ℕ → ℂ) : Prop := ∃ R : ℝ, ∀ n, ‖u n‖ ≤ R

/-- Eventually periodic. -/
def EventuallyPeriodic (u : ℕ → ℂ) : Prop := ∃ l n : ℕ, 0 < n ∧ ∀ j, l ≤ j → u (j + n) = u j

/-- Periodic (from the start). -/
def IsPeriodicSeq (u : ℕ → ℂ) : Prop := ∃ n : ℕ, 0 < n ∧ ∀ j, u (j + n) = u j

/-- Definition 1.2: exactly one bounded forward orbit of the critical point, and it is strictly preperiodic. -/
def IsMisiurewicz (p q : ℕ) (a : ℂ) : Prop :=
  (∃! u : ℕ → ℂ, IsCriticalOrbit p q a u ∧ OrbitBounded u) ∧
  ∀ u : ℕ → ℂ, IsCriticalOrbit p q a u → OrbitBounded u → EventuallyPeriodic u ∧ ¬ IsPeriodicSeq u

end Misiurewicz
