{
  "action": "deepen",
  "reason": "Duals of simple rank-three matroids offer a whole-class test at growing rank. Unlike the sampled Pappus extensions, this search can cover every realizable line-size distribution at a fixed ground-set size without enumerating matroids.",
  "hypothesis": {
    "idea": "Test whether concentrating pairs on long lines can destroy real-rootedness in the dual. For fixed n, let P₀ be Γ for the dual of U(3,n), and Pₛ be Γ for the dual of the rank-three matroid with one s-point line and all other lines of size two. If Lₛ counts s-point lines of M, then Γ for M* should equal P₀ + Σ_{s≥3} Lₛ(Pₛ−P₀).",
    "why": "The reduction is exact via rank sequences: the first two elements of a permutation raise rank, and the third rank increase occurs at position k in exactly Σₛ Lₛ (s)_{k−1}(n−s)(n−k)! permutations, with (s)_{k−1} a falling factorial. Duality reverses and complements each rank word. Flag counts are linear in the rank-word enumerator via catenary data, and the chain expansion of H* is linear in flag counts.",
    "compute": "Start at n=12 (dual rank 9). Compute P₀ and each Pₛ by DH*=V, grouping flats by counts on and off the distinguished line. Since Σₛ Lₛ binom(s,2)=binom(n,2), every candidate is a convex combination of Q₂=P₀ and Qₛ=P₀+[binom(n,2)/binom(s,2)](Pₛ−P₀). Seek common alternating rational separators for these polynomials as n increases; success excludes every simple rank-three primal at that n. If separation fails, use the offending line sizes to target explicit projective-plane restrictions or specified block packings. A formal corner is not a counterexample: certify only a realized matroid, recomputed from its flats, with an exact square-free Sturm count."
  }
}
