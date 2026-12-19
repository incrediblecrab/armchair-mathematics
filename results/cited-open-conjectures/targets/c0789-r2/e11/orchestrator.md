{
  "action": "deepen",
  "reason": "At s=15, every surviving transitive case contains C₁₅. Counting cyclic arc differences couples all seven factor orbits before any permutations are enumerated, giving a cheaper exact test than searching 14! seeds per orbit.",
  "hypothesis": {
    "idea": "A C₁₅-invariant solution must admit seven compatible integer profiles. Test those first, then lift surviving profiles to directed factors.",
    "why": "On {∞}∪Z₁₅, normalize seed d by 0→∞→d for d=1,…,7. Let n_d(r) count finite arcs x→x+r. For j=1,…,7 put H_dj=n_d(j)+n_d(−j) and A_dj=n_d(j)−n_d(−j). Counting agreements over all translates of each seed and its inverse gives HHᵀ=14I+26J and AAᵀ=16I. Each H row sums to 14, and summing arc displacements gives ∑j·A_dj≡−d mod 15.",
    "compute": "Enumerate row pairs (H_d,A_d) satisfying the diagonal, sum and congruence constraints, with H_d±A_d nonnegative and even. Join rows from distinct distances only when their H dot product is 26 and their A dot product is 0. For each seven-row solution, recover n and assign start sets S_d(r) of those sizes: they partition Z₁₅\\{0}, their translates S_d(r)+r partition Z₁₅\\{d}, and the ordered differences within the sets of each seed cover every nonzero residue exactly once. Enforce all remaining translate and inverse agreement tests. For a survivor, develop the factors and verify the full 242×242 incidence Gram certificate; an exhaustive failure excludes only the transitive case."
  }
}
