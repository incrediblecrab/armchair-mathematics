{
  "action": "deepen",
  "reason": "Target structured deletions of PG(4,q) for q>2, but test the actual discriminant as well as the flag inequality. An exact negative mean discriminant guarantees a failing restriction; a negative discriminant of the mean polynomial does not.",
  "hypothesis": {
    "idea": "Fix a hyperplane J in PG(4,q) and retain exactly a uniformly chosen points inside J and b outside, independently between the two strata. Unequal densities can change the contributions of planes contained in J and planes crossing it. Start with q=3,4 and vary both counts.",
    "why": "The means of B²−4AC and W₁W₃−AW₁₃ require only second moments of flag counts. These can be computed without enumerating restrictions: two ambient flags refine to two complete flags whose relative position is one of 120 permutations.",
    "compute": "Include the ambient top in each flag's spanning test so nonspanning samples contribute zero. For each step F<G, use Möbius inversion over F≤U≤G: the term μ(U,G) requires avoiding G\\U. For a pair of expanded flags, choose a common adapted basis. Average J over normal-vector supports S with multiplicity (q−1)^(|S|−1); this gives the forbidden-union sizes inside and outside J, hence the exact avoidance probability by two hypergeometric ratios. Weight relative positions by their flag counts and divide out refinement multiplicities. Search negative-mean strata first, then sample the smallest-margin strata. For any candidate, list its retained points, recompute H* by direct flat-lattice inversion, and certify B²−4AC<0. Neither a flag failure nor a positive mean settles the conjecture."
  }
}
