{
  "action": "deepen",
  "reason": "At n=10, a single 21-point set would refute the conjecture. The 18 CRT direction pairs give a necessary condition on every such set, and compatibility between two directions can be tested exactly before branching on coordinates.",
  "hypothesis": {
    "idea": "Search exhaustively for a 21-point counterexample in C₁₀² by starting with its lowest-scoring projection, without assuming any symmetry of the set.",
    "why": "For a direction pair let P₂, P₅ and P₁₀ count ten-subsets whose projected sum vanishes modulo 2, 5 and 10. Its score is S=18P₁₀−3P₂−6P₅+binom(21,10). The 18 scores sum to 180N, where N counts ten-point zero sums. Thus a counterexample has a profile with S≤0. For two projections, their row intersections have capacity 0 or gcd(det,10), so an integral flow test decides exactly whether two proposed profiles can coexist.",
    "compute": "Enumerate nonpositive profiles up to affine relabeling. For each, lower-bound the total score using the least compatible score in each of the other 17 directions; discard only if the total bound is positive. Next test height-zero occupancies: enumerate the possible restricted horizontal sumsets in each row and discard a profile if one occupancy gives all of C₁₀ for every row realization. Branch on surviving row masks. For any candidate, publish its 21 coordinates and independently count all 352716 ten-subsets; only a count of zero certifies a counterexample."
  }
}
