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


#check Finset.powersetCard
#check Finset.mem_powersetCard
#check Finset.card_powersetCard
#check Finset.card_filter
#check Finset.sum_comm
#check Finset.sum_comm'
#check Finset.sum_filter
#check Finset.card_le_card_of_injOn
#check Finset.card_bij
#check Nat.choose_mul
#check Nat.choose_symm
#check Nat.mul_pow
#check pow_lt_pow_iff_left₀
#check Nat.pow_lt_pow_iff_left
#check Finset.card_sdiff_of_subset
#check Finset.sdiff_union_of_subset
#check Finset.union_sdiff_of_subset
#check Finset.sdiff_union_self_eq_union



end Problem
