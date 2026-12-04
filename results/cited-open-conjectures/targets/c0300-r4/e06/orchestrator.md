{
  "action": "deepen",
  "reason": "Order 25 is the first unresolved order. Every remaining candidate has minimum degree two, and an odd-order graph cannot be cubic. Deleting a degree-two vertex therefore gives an exact extension test that applies to every candidate, not just those with a tight 24-vertex core.",
  "hypothesis": {
    "idea": "A counterexample at order 25 exists exactly if some reduced candidate has a degree-two vertex x whose neighbors u and v cannot attain joint inclusion probability 1/8 in a distribution on independent sets of G−x with every marginal exactly 3/8.",
    "why": "Marginals above 3/8 can be thinned to equality by randomly deleting vertices. With both neighbor marginals equal to 3/8, the probability of missing both is 1/4 + P(u,v ∈ I). This is exactly the probability available to x, so the extension succeeds if and only if the joint probability reaches 1/8. Equality passes.",
    "compute": "Enumerate the reduced order-25 candidates directly; G−x need not itself satisfy the census reductions. For each candidate, choose one degree-two vertex and maximize the joint probability over core distributions with exact 3/8 marginals. Certify a pass with a rational feasible distribution reaching 1/8. For any strict failure, retain graph6 and extract nonnegative integer weights on G; independently compute the maximum independent-set weight M and verify 8M < 3Σw before claiming a counterexample."
  }
}
