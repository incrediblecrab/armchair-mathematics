{
  "action": "deepen",
  "reason": "The last two epochs searched for counterexamples. Return to P using minimum strict order: deleting two vertices and replacing them with one freely chosen vertex tests smaller graphs that neither deletion nor arc insertion alone tests.",
  "direction": "P",
  "hypothesis": {
    "idea": "Some pair in a minimum-order strict graph can be replaced by one vertex while keeping the exterior weights fixed. Take w=M⁻¹1, delete a pair to get H, and recompute each weighted gap bᵢ and reached set Rᵢ=Fᵢ∪Sᵢ in H. Give the replacement weight t>0, incoming set I, and outgoing set O disjoint from I.",
    "why": "The repaired gap at i∈I is exactly bᵢ+t−w(O∖Rᵢ). At i∉I it is bᵢ−t if Fᵢ meets I, and bᵢ otherwise. Thus for fixed t it suffices to use the least I containing every i with bᵢ≤0 and closed under adding i with bᵢ≤t and Fᵢ meeting I: shrinking any feasible I to this closure preserves feasibility. The replacement itself is strict exactly when 2w(O)>w(O∪N_H⁺(O)). A feasible repair contradicts minimum order.",
    "compute": "Formalize the gap identities and least-I lemma first. Split t at the positive bᵢ; within each open interval I is constant and its row constraints only loosen as t increases. For each pair, first optimize the replacement gap over O⊆(⋂ᵢ∈I Rᵢ)∖I by a maximum-closure cut, then test unrestricted O with the exact row budgets. Use the resulting necessary inequalities for every failed pair together with Mw=1 to seek a forced repair; that existence step is unproved."
  }
}
