{
  "action": "deepen",
  "reason": "Settle (k,q)=(18,5) exactly. Unlike a matching-profile search, this test can certify nonexistence, and the larger arm list has only 1,048,576 entries.",
  "hypothesis": {
    "idea": "Test whether Λ₁₈,₅ has no backtrackless circuit of length 22, which would contradict g₁₈=22.",
    "why": "By the zero-edge reduction, it suffices to test circuits through the zero edge. Cutting such a circuit at its opposite right vertex gives arms of lengths 11 and 10 from the zero left and zero right vertices. Independent left and right color scalings preserve (1), so the first new color on each arm can be normalized to 1.",
    "compute": "Generate both normalized backtrackless arm lists using (1): 4^10 arms from the left and 4^9 from the right. Match full terminal right vertices, accepting exactly when the two predecessor left colors differ. If a pair matches, output its cyclic color sequence and replay all 374 incidence equations and all 22 cyclic backtrack tests. If none matches, output the exact compatible-pair count and a reproducible exhaustive enumerator; together with the paper's lower bound, zero matches certifies girth greater than 22."
  }
}
