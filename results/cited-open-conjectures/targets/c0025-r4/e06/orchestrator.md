{
  "action": "team",
  "reason": "The order scan stops immediately before PSU₄(3), and sporadic coverage is still partial. A third search using low-rank permutation characters can test actions even when subgroup fusions and tables of marks are unavailable.",
  "hypothesis": {
    "idea": "Test three sets in parallel: all maximal stabilizers of PSU₄(3); untested sporadic maximal stabilizers with published character tables; and rank-2 or rank-3 actions of larger simple groups in the ordinary character-table catalogue.",
    "why": "The third search needs only the ambient table to screen candidates. A transitive permutation character contains the trivial character once, and its squared norm is the rank. Thus at rank 2 it is 1+χ, and at rank 3 it is 1+χ+ψ for distinct nontrivial irreducibles.",
    "compute": "For each stabilizer, first sum classes of orders absent from it; if that does not exclude a violation, resolve which ambient classes it meets using a verified fusion or coset character. For the rank search, enumerate the indicated sums, retaining only nonnegative integer-valued characters whose degrees divide |G|. Compute D as the sum of sizes of classes where the character vanishes. If 325D<89|G|, identify an explicit proper H and verify that its coset character equals the candidate before reporting G/H and the zero-class sizes as a certificate."
  }
}
