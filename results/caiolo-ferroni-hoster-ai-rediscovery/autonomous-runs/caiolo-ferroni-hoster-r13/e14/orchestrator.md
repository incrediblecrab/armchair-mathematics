{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but duals of rank-five matroids offer a targeted final test: the prefix-excess budget rises from three to four, and the unbounded last block can be handled exactly rather than sampled.",
  "hypothesis": {
    "idea": "For each rank r from 5 through 24, test whether the flag-profile gamma polynomials for truncations of rank-five duals have common alternating separators.",
    "why": "The matroid gamma polynomial is a sum of these profile polynomials. Common separators would therefore exclude every matroid in the tested family, with no ground-set size bound. A failure identifies profiles to target, not a counterexample.",
    "compute": "Enumerate positive prefix sizes d₁,…,dᵣ₋₁ with Σ(dᵢ−1)≤4 and leave dᵣ=m≥2 symbolic. For a required decreasing run of block minima from i to j, its probability is ∏_{k=i+1}^j dₖ/(dᵢ+⋯+dₖ). Multiply over disjoint runs and use inclusion-exclusion to obtain each exact ascent-set probability. Only the last run depends on m, so clear positive denominators and certify separator signs for all integer m≥2 by exact root isolation. If separation fails, target the conflicting profiles with explicit rank-five laminar matroids, varying block sizes and capacities. Report a counterexample only after rebuilding H* from the kernel recurrence and certifying by Sturm that its square-free part has fewer distinct nonpositive roots than its degree."
  }
}
