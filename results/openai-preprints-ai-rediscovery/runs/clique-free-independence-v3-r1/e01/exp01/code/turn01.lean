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


def regDouble {V : Type} (G : SimpleGraph V) (fill : V → Prop) :
    SimpleGraph (Bool × V) where
  Adj a b := (a.1 = b.1 ∧ G.Adj a.2 b.2) ∨
    (a.1 ≠ b.1 ∧ a.2 = b.2 ∧ fill a.2)
  symm := by
    rintro a b (⟨h, e⟩ | ⟨h, e, f⟩)
    · exact Or.inl ⟨h.symm, e.symm⟩
    · exact Or.inr ⟨Ne.symm h, e.symm, e ▸ f⟩
  loopless := by simp

#check SimpleGraph.IsNClique
#check SimpleGraph.IsNClique.isClique
#check SimpleGraph.IsNClique.card_eq
#check SimpleGraph.CliqueFree
#check SimpleGraph.IsClique
#check SimpleGraph.IsIndepSet
#check SimpleGraph.indepNum
#check SimpleGraph.IsIndepSet.card_le_indepNum
#check SimpleGraph.exists_isIndepSet_card_eq_indepNum
#check SimpleGraph.degree
#check SimpleGraph.card_neighborFinset_eq_degree
#check SimpleGraph.mem_neighborFinset
#check Finset.card_map
#check Finset.card_filter_add_card_filter_neg_eq_card
#check Finset.card_le_card_of_injOn
#check Finset.exists_mem_ne
#check Finset.exists_mem_notMem_of_card_lt_card
#check Finset.card_le_one
#check Finset.card_attach
#check Function.Embedding.sectR



end Problem
