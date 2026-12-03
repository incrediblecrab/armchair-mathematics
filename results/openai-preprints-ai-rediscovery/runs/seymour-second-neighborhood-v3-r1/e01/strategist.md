[
  {
    "idea": "Use vertex deletion to force a directed cycle of tight vertices in any smallest counterexample.",
    "why": "Deleting x cannot enlarge any surviving vertex’s second neighborhood. If v is bad before deletion and good afterward, its first neighborhood must lose x, its original degree gap must be exactly one, and it cannot lose even one second neighbor.",
    "compute": "Prove the deletion lemma in Lean on the subtype {u // u ≠ x}, comparing neighbor finsets under the inclusion into V. Mark v → x when v has gap one and every second neighbor of v has a two-step witness avoiding x. Apply minimality separately to each deletion.",
    "progress_signal": "A Lean lemma showing every vertex of a smallest counterexample has a marked incoming edge. Finiteness then forces a directed cycle of marked edges, giving a concrete configuration to target for simultaneous deletion."
  },
  {
    "idea": "Search for a counterexample among independent-set blow-ups using exact linear feasibility rather than enumerating graph orders.",
    "why": "For a template H, let M[i,j] be 1 for a first neighbor, −1 for a second neighbor, and 0 otherwise. Replacing vertex j by x[j] independent clones makes the first-minus-second degree gap at every clone of i exactly (Mx)[i]. Asymmetry prevents a two-step path from returning to its starting block.",
    "compute": "Enumerate strongly connected oriented templates on at most five vertices. For each, seek a rational solution to x ≥ 1 and Mx ≥ 1, or a dual certificate y ≥ 0, y ≠ 0, Mᵀy ≤ 0. Scale rational certificates to integers and check the inequalities exactly.",
    "progress_signal": "A primal certificate gives explicit clone sizes for an answer_notP candidate. A dual certificate rules out every blow-up of that template, with no bound on clone sizes, since yᵀMx would have to be both positive and nonpositive."
  },
  {
    "idea": "Prove the conjecture for two prime cyclic orbits by counting reachable vertices separately in each orbit.",
    "why": "Label both layers by ZMod p and assume simultaneous translation preserves edges. Choose the layer with smaller cross-outdegree. Write S for its internal offsets, X for its outgoing cross offsets, Y for the reverse cross offsets, and s, x, y for their sizes. Then x ≤ y, x+y ≤ p, and 2s+1 ≤ p.",
    "compute": "Set A = S ∪ {0}. For x > 0, use Cauchy–Davenport to show the radius-two ball contains at least max(2s+1, x+y) home vertices, using A+A and {0} ∪ (X+Y), and at least s+x opposite vertices, using A+X. The key asymmetry check is 0 ∉ X+Y. For x = 0, use A+A alone.",
    "progress_signal": "Splitting on x ≤ s versus x > s gives a ball of size at least 1+2(s+x), exactly the required bound. This yields a specific restricted Lean theorem to compile before attempting three or more orbits."
  }
]
