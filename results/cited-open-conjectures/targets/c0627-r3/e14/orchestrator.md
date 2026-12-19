{
  "action": "deepen",
  "reason": "No counterexample is certified. The first open ten-double profiles at ranks 6 and 7 admit the same exact graph search: deleting two singles from any rank-7 counterexample leaves a 33-term sequence that must still avoid a 21-sum.",
  "hypothesis": {
    "idea": "Test whether any ten doubled sites and thirteen singles can avoid a 21-sum, starting with the 108 full-affine-rank ten-site cap classes in rank 7. A surviving 33-term core is at threshold in rank 6; in rank 7 it needs two more singles.",
    "why": "Let D be the ten doubled sites, counted once, and let U be the union of the difference spans of their 945 perfect matchings. The sums of exactly ten double-site terms are precisely σ(D)+U: relative to taking one copy per site, every doubled choice pairs with an omitted site. For the thirteen singles X, put c=(σ(D)+σ(X))/2. Avoiding a witness using ten double-site terms and eleven singles forces Y=X−c to be a 13-clique in the graph with distinct u,v adjacent iff u+v is outside U. This loses no possible core: given Y, recover c=σ(D)+σ(Y) in characteristic three.",
    "compute": "Enumerate cap 13-cliques, reconstruct X, and compute the unrestricted indexed counts for each core S by group-ring DP. Reject if N₂₁⁰(S)>0. In rank 6, zero is already a certificate. In rank 7, test every legal pair of new singles a,b using the exact count N₂₁⁰(S)+N₂₀⁻ᵃ(S)+N₂₀⁻ᵇ(S)+N₁₉⁻⁽ᵃ⁺ᵇ⁾(S). Report a counterexample only with explicit coordinates and zero unrestricted count at length 33 or 35, respectively."
  }
}
