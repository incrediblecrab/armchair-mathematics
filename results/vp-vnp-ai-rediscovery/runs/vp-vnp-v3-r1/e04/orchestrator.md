{
  "action": "deepen",
  "direction": "bound",
  "reason": "Build a single VNP-complete family directly from `Computes`, without assuming Hamiltonian-cycle completeness. This would give both directions of the proposed reduction to one explicit lower-bound target, though it would not itself decide P.",
  "hypothesis": {
    "idea": "Use a universal verifier indexed by m. For gate t and homogeneous degree k = 1,…,m, form a parameterized linear combination of degree-k predecessors, products of two predecessors with positive degrees summing to k, and input variables when k = 1. Represent each gate’s constant term by an independent scalar parameter rather than recursively computing it.",
    "why": "Specializing the parameters reproduces each homogeneous layer of any m-gate verifier through degree m: in a product gate, terms involving a constant part become scalar multiples of predecessors. Higher layers cannot feed lower ones, even if intermediate degrees are huge. Positive-degree splits keep the universal verifier’s total degree polynomial in m, including its parameters.",
    "compute": "First prove the gate-by-gate specialization identity and an O(tk) total-degree bound for layer (t,k). Then sum the universal output over m witness bits with mask ∏ᵢ(1−bᵢyᵢ): specialize bᵢ to 0 for used bits and 1 for padding, so every original assignment has exactly one contributing extension even in characteristic two. Target the Lean equivalence `U F ∈ VP F ↔ VP F = VNP F` via circuit specialization and polynomial reindexing."
  }
}
