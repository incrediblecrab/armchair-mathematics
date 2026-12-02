{
  "action": "team",
  "reason": "The Tits action attains equality. Three complementary tests can screen whole sets of actions rather than another isolated stabilizer; two need no subgroup fusion.",
  "hypothesis": {
    "idea": "Look for a small-rank action with unusually many elements fixing exactly one point, while checking the remaining exceptional stabilizers and alternating subset actions independently.",
    "why": "If p₁ is the proportion fixing exactly one point, transitivity gives p₁ ≥ 1−2δ. A counterexample therefore needs p₁ > 147/325. If g fixes exactly one point, N_G(⟨g⟩) stabilizes that point, so its order must divide |H|. This tests more than whether g can lie in H.",
    "compute": "1. Screen rank-two and rank-three actions in available simple-group character tables. Enumerate 1+χ and 1+χ+ψ with distinct nontrivial irreducibles at maximal-subgroup indices; reject candidates whose restrictions to cyclic subgroups give impossible orbit counts. Sum class sizes at zeros and verify any strict hit against an actual action. 2. For every remaining maximal index of F₄(2) and ³D₄(2), sum the mass of cyclic classes passing the normalizer-divisibility test. Discard indices with upper bound ≤147/325; resolve survivors by power-compatible subgroup fusion. 3. Screen A_n on k-subsets for 5≤n≤60 and 1≤k<n/2. For each even cycle type compute all attainable sums of cycle lengths once; an unattainable k contributes its exact type mass to δ. Report the minimum with (n,k), distinguishing equality from a strict hit."
  }
}
