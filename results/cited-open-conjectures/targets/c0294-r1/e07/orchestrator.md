{
  "action": "deepen",
  "reason": "Test vertex connectivity rather than minimum semidegree. Yeo’s theorem makes 2-connectivity sufficient for Hamiltonicity on a two-per-class selection. A cut-score bound appears to settle the entire remaining pair (c,k)=(6,2) for every r, and the same calculation is stronger at c=7 and 9.",
  "hypothesis": {
    "idea": "Every regular c-partite tournament with c≥6 and r≥2 has a two-per-class selection that stays strongly connected after deleting any one vertex.",
    "why": "At c=6 let S=Σ_v(d⁺(v)−5)² on a uniform pair selection. Root variance gives E[S]≤30. A singleton source or sink component after one deletion forces some original semidegree ≤1 and hence S≥20. Otherwise the smaller of two distinct source and sink components has size t=3,4,5. Its mean indegree or outdegree is at most 1+(t−1)/2. Using the fixed total score on the complementary vertices and rounding to integer scores gives S≥36 in all three cases. Thus one moderately low-degree root is not enough to obstruct connectivity.",
    "compute": "Verify Yeo’s connectivity criterion and the three cut minima. Bound the probability p of any semidegree ≤1 by the rooted Poisson-binomial tail comparison: p≤24(1+10)/2¹⁰=33/128. If every selection failed 2-connectivity, E[S]≥36−16p≥255/8>30. Replay this certificate for c=7 and 9 to close all remaining k=2 cases. Then test the same score bound for larger k by deleting k−1 vertices and subtracting missing within-class pairs from each component’s internal edge count."
  }
}
