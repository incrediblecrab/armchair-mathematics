{
  "action": "deepen",
  "reason": "Order 26 is the first unresolved order in the reported census. Deleting both ends of an edge gives an exact extension test on 24 vertices that applies even to cubic candidates.",
  "hypothesis": {
    "idea": "An adjacent pair u,v could obstruct extension because both vertices need disjoint shares of the same core distribution.",
    "why": "Let A and B be the events that a sampled independent set of G−{u,v} misses all remaining neighbors of u and v, respectively. Extension is possible exactly when one core distribution gives every core vertex marginal at least 3/8 and satisfies P(A)≥3/8, P(B)≥3/8, and P(A∪B)≥3/4. These are precisely the conditions for assigning disjoint probability masses of 3/8 to u and v, splitting atoms if needed.",
    "compute": "Test reduced order-26 candidates, cubic first. Choose one edge per graph and maximize min(P(A), P(B), P(A∪B)/2) over eligible core distributions. Do not restrict the cores to reduced order-24 classes: deleting an edge’s endpoints need not preserve those reductions. An optimum of 3/8 passes. For any strict failure, output the graph and integer vertex weights w with an exact maximum independent-set weight M satisfying 8M<3Σw."
  }
}
