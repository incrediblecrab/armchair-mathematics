{
  "action": "deepen",
  "reason": "At q=16, one successful flow can rule out more than one matrix or support. Its margin pair gives an exact constraint that every counterexample must satisfy. Reuse those constraints across the unresolved supports instead of testing them one at a time.",
  "hypothesis": {
    "idea": "A small collection of 96-term margin pairs covers the remaining 17-cell A×A matrices with quarter-cap sum 35.",
    "why": "For fixed margins R,C, integral max-flow says M blocks the pair exactly when some row set I and column set J satisfy M(I,Jᶜ) ≤ R(I)−C(J)−1. This disjunction is linear in the unknown caps and excludes every matrix admitting those margins, not just the matrix that produced the flow.",
    "compute": "Search over 5×5 integer caps 0≤Mᵢⱼ≤15 with total 186, 17 positive cells and Σ⌊Mᵢⱼ/4⌋=35. For each candidate, test nonnegative R,C of total 96, each congruent modulo 16 to a multiple of (−1,1,1,1,−2). On a successful flow, add the blocking disjunction for that pair and repeat. If the constraints become infeasible, the collected pairs cover the slice; reuse them for supports of size ≥18. If a candidate blocks every pair, retain M and a violating cut for each pair: together they certify that its indexed 96-term zero-sum count is exactly zero."
  }
}
