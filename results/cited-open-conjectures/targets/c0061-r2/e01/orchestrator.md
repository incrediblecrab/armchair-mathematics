{
  "action": "team",
  "reason": "The finite-variable formula gives an exact signed count: a negative coefficient occurs precisely when odd sorting permutations outnumber even ones for the same Schur index and degree. Three searches can test different ways this might happen.",
  "hypothesis": {
    "idea": "Test three regimes in parallel: the tight staircase λ=2δ, where δ=(n−1,…,0); nonuniform gap patterns, where changing one gap can remove a cancellation; and coefficients just below the top degree at larger n.",
    "why": "Set λ_n=0 without loss, since a common shift only multiplies by a determinant power. For fixed n it also suffices to test gaps from 2 through n: each exponent before sorting is λ_i plus a score in [0,n−1], so reducing a gap larger than n to n preserves strict separation across that cut and merely translates the affected Schur indices.",
    "compute": "Expand x^λ∏_{i<j}(x_i+t x_j). For each endpoint choice let b be its exponent vector and k its number of x_j choices. Discard repeated exponents; otherwise add the sorting sign to the bin (sort_desc(b)−δ,k). This computes the Schur coefficient by alternation. First test staircases in all degrees; independently exhaust capped gap patterns starting at small n; at larger n start from all x_j and flip at most four factors to cover degrees binom(n,2)−r for r≤4. For any negative bin, report n, λ, μ, k and independently recount its even and odd contributions."
  }
}
