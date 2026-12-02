{
  "action": "swarm",
  "reason": "Diameter 5 is the first possible failure: for d ≤ 4, every distance allowed by (2) is already an endpoint. A sweep of realized intersection arrays can test sporadic graphs exactly, while parallel family calculations cover parameters absent from catalogues.",
  "hypothesis": {
    "idea": "Look for a late drop in the θ₁ cosine sequence: an interior distance i retains a large cosine, but both endpoint cosines fall far enough to outweigh their larger squared distances.",
    "why": "The common positive factor 1−u₁ cancels. An interior i refutes the claim exactly when i²(1−uⱼ)−j²(1−uᵢ) is strictly positive for both j=d−1 and j=d. No comparison with other interior distances is needed.",
    "compute": "Screen realized arrays in increasing diameter; independently test antipodal covers, bipartite families, and classical-parameter families. For each array, isolate the second-largest root of its tridiagonal intersection matrix, compute the cosines by its three-term recurrence, and evaluate both signs exactly for floor(d/2)<i≤d−2. For any hit, identify a graph construction realizing the array; a merely feasible array is not a certificate."
  }
}
