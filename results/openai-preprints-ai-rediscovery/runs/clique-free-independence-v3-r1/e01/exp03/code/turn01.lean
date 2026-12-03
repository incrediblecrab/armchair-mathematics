import Mathlib

namespace Problem

noncomputable def averageDegree {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)

def P : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree r → 2 ≤ averageDegree G →
        c * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
          (G.indepNum : ℝ)


theorem wheel6_calibration :
    16 * (3025 : ℕ)^40 * 13^39 * 27^81 < 24^78 * 40^120 := by
  decide

-- Equivalently, 3025^40 / (24^78 * (120 choose 39)) < 2/3.
-- Restricting a 39m-set to have exactly 39 vertices in each of m groups
-- of 120 gives (120m choose 39m) ≥ (120 choose 39)^m.
theorem wheel6_tile_contraction :
    3 * (3025 : ℕ)^40 * Nat.factorial 39 * Nat.factorial 81 <
      2 * 24^78 * Nat.factorial 120 := by
  decide



end Problem
