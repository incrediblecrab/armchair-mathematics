[
  {
    "idea": "Test rank-7 paving matroids with one large hyperplane and a tunable number of circuit-hyperplanes. Use ground set {0,…,N−1}, 10≤N≤32, and large hyperplane B={0,…,h−1}, 8≤h≤N−2.",
    "why": "A size-h hyperplane and a size-7 hyperplane change flag counts in different proportions: they contain binom(h,j) and binom(7,j) rank-j flats for j≤5. This tests more than the circuit-hyperplane count of sparse paving, while keeping the gamma polynomial cubic.",
    "compute": "Group the 7-sets having at least two points outside B by their sum modulo N. Choose a largest residue class of size C, breaking ties by smallest residue, and take its first c members lexicographically. No two share six points, and none shares six with B. Declare B, these c sets, and all uncovered 6-sets to be the hyperplanes. Compute C by subset-sum DP. In Theorem 4.9 group flags by hyperplane size: the three counts are 1, c, and binom(N,6)−binom(h,6)−7c. Thus Γ is affine in c and its discriminant has degree at most four in c. Minimize it on integers 0≤c≤C using endpoints and integers flanking real critical points.",
    "progress_signal": "A negative minimum gives explicit parameters (N,h,c) and a realizable witness. Recompute its cubic by the U recurrence. A nonnegative minimum for each (N,h) excludes every tested c, not just sampled densities."
  },
  {
    "idea": "Search every spanning restriction of the binary rank-6 configuration with columns (v,0), (0,v), and (v,v), for nonzero v in F₂³. Three 7-bit masks specify the matroid.",
    "why": "The three rank-3 spaces meet pairwise only at zero, yet columns with the same v form a transversal 3-circuit. Independent masks can remove those circuits without removing either coordinate plane. This changes mixed flags in a way that gluing projective spaces along a common flat does not.",
    "compute": "There are 2²¹ masks before quotienting by simultaneous GL(3,2) and permutations of the three spaces. Precompute inclusions among the 2,825 subspaces of F₂⁶. For each orbit representative retain W exactly when the selected columns in W span W; these are precisely the flat spans. Run the U recurrence modulo x³. If h₀,h₁,h₂ are the first coefficients of H*, then Γ=a+bt+ct² with a=h₀, b=h₁−5a, c=h₂−10a−3b.",
    "progress_signal": "Return the three masks and a flag-count verification of b²−4ac<0 for any hit. Otherwise the maximum exact ratio 4ac/b² measures the closest approach to failure, with 1 the collision threshold rather than a counterexample."
  },
  {
    "idea": "Test unequal series extensions of the dual Vámos matroid. Let V have four pairs A,B,C,D and bases all 4-sets except the pair unions AB, AC, AD, BC, BD. Replace element i by mᵢ parallel copies in V, then take the matroid dual M.",
    "why": "In M, filling the last copy of a class can change the rank of the remaining Vámos support. Whether it does depends on which pair unions remain, not just their size. Unequal series lengths place these exceptional incidences at different ranks while retaining a nonrepresentable minor.",
    "compute": "Test m∈{1,2}⁸, then let one or two entries lie in {3,5,8} with all others 1, modulo symmetries of V. For a subset with class counts u, its rank is Σuᵢ−4+rk_V({i:uᵢ<mᵢ}). Keep u as a flat profile iff every available one-coordinate increment raises rank. In the U recurrence the number of supersets of profile w≥u above a fixed u-flat is ∏ᵢ binom(mᵢ−uᵢ,wᵢ−uᵢ). This uses at most 6,561 profiles per case and reaches rank 18.",
    "progress_signal": "Record m, Γ, and the Sturm variations at −∞ and 0 for the square-free part of Γ. A variation difference below its square-free degree certifies a nonreal pair, since Γ has positive constant term and no positive zero. Verify any deficit independently by Theorem 4.9; a repeated negative zero alone does not count."
  }
]
