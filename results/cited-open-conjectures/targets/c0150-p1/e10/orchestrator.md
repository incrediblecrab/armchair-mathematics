{
  "action": "deepen",
  "reason": "The evidence favors the conjecture through order 26. Order 27 is the first unresolved case, and a second exact invariant lets the search use smaller batches without missing a collision.",
  "hypothesis": {
    "idea": "Search all order-27 trees within classes indexed by the leaf count ℓ and the number b of leaves whose neighbor has degree two.",
    "why": "The primitive-26th-root test recovers ℓ. At a primitive 25th root ζ, [(1−q^25)F_T(q)] at ζ equals binom(ℓ,2)/(1−ζ)^2 + b·(1/(1−ζ)^2 − 1/(1−ζ²)). Indeed, the complement of a connected 25-vertex set is either two original leaves or a pendant two-vertex path. Only in the latter case can the edge between the omitted vertices be retained. The multiplier of b is nonzero, so equal specializations force both batch indices to agree.",
    "compute": "Enumerate sorted multisets of rooted branches at the unique centroid, with sizes at most 13 summing to 26. Check that the total is 751065460 trees. Within each (ℓ,b) batch, sort F_T(2) modulo 2^61−1. For every repeated residue, compare canonical tree codes and the exact integer polynomials F_T(q)·∏_{j=1}^{27}(1−q^j). Report a counterexample only for distinct codes with identical polynomials."
  }
}
