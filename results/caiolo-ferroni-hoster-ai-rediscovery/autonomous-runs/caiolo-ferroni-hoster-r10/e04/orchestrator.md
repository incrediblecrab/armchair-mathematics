{
  "action": "deepen",
  "reason": "The axes-and-diagonal search is covered through rank 18. Grid transversal matroids offer a different test: row and column supports cross, so varying their multiplicities changes flags at several ranks, yet clone symmetry keeps exact inversion tractable.",
  "hypothesis": {
    "idea": "Test 3×3 and 3×4 grids, of ranks 9 and 12. For each row or column B, take n_B ≥ |B| elements supported on its cells. A set is independent exactly when its elements can be matched to distinct cells in their supports.",
    "why": "Dense rows compete with dense columns for shared cells. Prioritize unequal multiplicities on both sides rather than the symmetric grid; row and column permutations remove equivalent cases.",
    "compute": "For clone counts a, compute rank(a) by minimizing |union(J)| + sum_{B outside J} a_B over subsets J of the row and column supports. Keep a as a flat exactly when adding one unused clone of any class raises rank. Each flat coordinate is either below |B| or equals n_B, giving at most 4096 candidate types on the 3×3 grid. Solve DH*=V with transition multiplicity product_B binom(n_B−a_B,b_B−a_B) from a to b. Start with multiplicity offsets n_B−|B| in {0,1,4,16,64}, then test the closest root pairs at rank 12. For a hit, report the grid, both multiplicity vectors, exact Γ, and a Sturm count proving its square-free part has fewer real roots than its degree."
  }
}
