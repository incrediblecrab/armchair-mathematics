[
  {
    "idea": "Keep the cubic tree’s degree sequence and level sizes fixed, but distribute its last level differently. At order 70, for example, the complete tree expands 12 parents across its three main branches as (8,4,0); test (4,4,4) and the intermediate allocations.",
    "why": "Consecutive filling minimizes mean distance, but the spectral radius also depends on how uneven the distance-matrix row sums are. Redistributing the same leaves tests whether reducing that unevenness can outweigh the increase in mean distance.",
    "compute": "Start with the radius-4 cubic ball on 46 vertices. Choose k of its 24 outer vertices and give each two children; the complete comparator C uses the first k. Enumerate choices up to sibling permutations: each main branch has 21 possible types, so there are only 1771 unordered triples across all k. For each all-vertex distance matrix D, take x=D^m 1. The minimum L and maximum U of (Dx)_i/x_i give exact rational bounds on its Perron root. Isolate the largest characteristic roots if bounds remain overlapping.",
    "progress_signal": "A branch triple with U(T)<L(C) supplies both a reproducible tree and a strict certificate. Conversely, if every noncomplete triple is certified at least as large as C, this entire frontier search is excluded."
  },
  {
    "idea": "Change the degree sequence rather than the frontier arrangement: test breadth-first trees with two or more vertices of intermediate degree at Δ=4 and 5.",
    "why": "The conjecture fixes only the maximum degree. Splitting the branching capacity of a saturated vertex between two vertices could reduce the spectral radius. The Wiener-index bound makes it possible to discard many whole degree sequences before comparing eigenvalues.",
    "compute": "For Δ²+2≤n≤60, enumerate nonnegative degree counts satisfying Σ_{j=2}^Δ (j−1)a_j=n−2 and a_Δ>0; the remaining vertices are leaves. Skip the complete tree’s sequence. Build the descending-degree breadth-first tree B for each sequence and compute W(B)=Σ_e s_e(n−s_e), where s_e is one component size after deleting e. If 2W(B)/n≥U(C), discard the entire sequence: B minimizes W within it, and every tree has ρ≥2W/n. Compare the remaining B directly with C using rational Perron bounds.",
    "progress_signal": "A degree-count vector with U(B)<L(C) specifies an explicit counterexample by the breadth-first construction. If B loses but its sequence passed the Wiener test, non-breadth-first trees of that sequence remain open."
  },
  {
    "idea": "Test whether growing identical binary subtrees at every leaf can reverse the spectral ordering of an irregular cubic seed and the complete cubic seed.",
    "why": "After expansion, each pair of seed leaves represents two large groups of vertices. Their separation matters much more than in the seed comparison. This tests irregularities in the interior, not another permutation of one incomplete level.",
    "compute": "Enumerate unlabelled trees H on k=6 through 10 vertices with maximum degree at most 3. Attach 3−deg_H(v) leaves to each v, and keep seeds for which no internal root puts all leaves on one or two consecutive levels. At each of the k+2 leaves grow a perfect binary subtree of height h in {1,2,4,8}, identifying its root with the leaf. The order is n=k+(k+2)(2^(h+1)−1). Expanding the complete cubic seed of order 2k+2 the same way gives C: each expansion preserves consecutive filling. For both trees, group descendants by seed leaf and depth, keeping internal seed vertices singleton. Sum distances from a representative into each group to obtain a quotient Q; symmetry makes these sums independent of the representative, so its Perron vector lifts to the full distance matrix.",
    "progress_signal": "Report H’s edge list, h, and positive integer vectors giving U(Q_T)<L(Q_C). That certifies a reversal for the full distance matrices; a reversal for the leaf-only matrices would not count."
  }
]
