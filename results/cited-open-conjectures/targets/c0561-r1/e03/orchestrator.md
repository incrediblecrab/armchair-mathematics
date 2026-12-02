{
  "action": "deepen",
  "reason": "The seven-coordinate obstruction can rule out every (10,4) counterexample, not just a symmetry class. The remaining test has only 128 candidate members and can be encoded exactly without enumerating all antichains.",
  "hypothesis": {
    "idea": "Every seven-coordinate Sperner family has D = 105h₀ + 90h₁ + 70h₂ + 42h₃ − 105|A| ≥ −13, including families using ranks outside 3 and 4.",
    "why": "For a size-211 counterexample, the eight fiber deficits sum to at most 105(210−211) = −105. Eight deficits of at least −13 sum to at least −104. Thus proving the local inequality would exclude the entire parameter pair.",
    "compute": "Test feasibility of D ≤ −14 with an exact pseudo-Boolean solver. Use member bits x_B and forbid every strictly comparable pair. For each |S| ≤ 3 and T ⊆ S, let m_ST certify a missing trace: impose m_ST + x_B ≤ 1 whenever B∩S = T, and z_S + Σ_T m_ST ≥ 1. Substitute h_j = Σ_{|S|=j} z_S; the positive coefficients make this feasibility encoding exact. By the completed ranks-3,4 search, any remaining bad fiber has an outside-rank member. Complement and relabel to pin that member to {1} or {1,2}; rank zero gives only a singleton family. Obtain checkable infeasibility proofs for both pins. If feasible, recompute all traces directly and use the explicit fiber to seed an eight-fiber extension search; a bad fiber alone is not a counterexample."
  }
}
