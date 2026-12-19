[
  {
    "idea": "At Δ=3 and n=90, try removing four leaves from four distinct parents rather than emptying two parents.",
    "why": "The closest rival in the log had two empty depth-4 parents and no degree-2 vertices. Four singly depleted parents give the same order but allow the vacancies to be distributed more evenly across root branches. The question is whether reducing the disparity in transmissions can outweigh the increase in mean distance.",
    "compute": "Start from the full cubic tree of height h=5 or 6. Delete r=4, 5, or 6 bottom leaves, requiring at least two parents to lose exactly one child. Enumerate patterns up to rooted symmetry by combining unordered child patterns indexed by deletion count. Compare each tree T to the consecutively filled C on n=3·2^h−2−r vertices using exact integer power ratios.",
    "progress_signal": "Record the smallest certified gap for each number of singly depleted parents. A counterexample certificate consists of the deleted leaf addresses and rational bounds U_t(T)<L_t(C). If every pattern instead satisfies L_t(T)>U_t(C), the exclusion covers mixed occupancies that the intact-pair search missed."
  },
  {
    "idea": "At Δ=4, exchange subtrees at different depths just before or after a whole root branch fills, preserving every vertex degree.",
    "why": "Only distances from the exchanged subtrees to the unchanged part of the tree can change. Near a branch-filling threshold, moving a subtree deeper can bring it closer to a large branch. Whether that trade helps depends on Perron weights, not just vertex counts.",
    "compute": "Build C from the full height-3 tree on 53 vertices by giving three children to each of its first k depth-3 leaves, for k=8,9,10,17,18,19. A root branch fills every nine expansions. Exchange the parent edges of two subtrees rooted at unequal depths in different root branches. Keep swaps that change the level counts; discard unrooted copies of C. With y=D(C)^12·1, prune exactly when yᵀD(T)y ≥ U_12(C)·yᵀy, then compute power-ratio bounds for survivors.",
    "progress_signal": "A negative value of yᵀ[D(T)−D(C)]y identifies a promising swap, not a win. Report k and the two subtree addresses only as a counterexample if U_t(T)<L_t(C)."
  },
  {
    "idea": "Test whether repeatedly filling every unused degree slot reverses the spectral ordering of two small trees.",
    "why": "At Δ=5, a seed vertex v receives (5−deg(v))·4^(j−1) descendants at attached depth j. Growth therefore changes how often each seed-to-seed distance occurs. A seed that loses to the complete tree in the paper’s proved range could win after expansion, even though every nonleaf in the expanded tree has degree 5.",
    "compute": "Enumerate noncomplete seeds S on m=11,12,13 vertices with maximum degree exactly 5. In each round simultaneously attach 5−deg(v) leaves to every current vertex. Test h=1,2,4,8,16 rounds. The same expansion of C(m,5) preserves consecutive filling, so it is the baseline at n=4^h·m+2(4^h−1)/3. Apply D exactly with one coordinate per seed vertex and attached depth: moving from parent to child changes Dx by the total weight minus twice the child-subtree weight. This needs at most 221 coordinates.",
    "progress_signal": "Look for a reversal from the known seed ordering. The seed edge list, h, and rational bounds U_t(T)<L_t(C) certify it without listing the expanded tree. If bounds overlap persistently, isolate the largest roots of the two exact distance quotient polynomials; equality does not refute minimality."
  }
]
