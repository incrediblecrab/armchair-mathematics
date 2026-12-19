[
  {
    "idea": "Keep every degree and level size fixed; change only which branches receive the last level. Start with the full degree-3 tree of height 4 and give each of k selected depth-4 leaves two children. Its order is n = 46 + 2k; consecutive selection gives the paper's tree C.",
    "why": "Consecutive filling shortens distances within the filled branches, but can leave a newly expanded branch far from most other new leaves. Redistributing sibling pairs tests whether reducing those large distances matters more to the Perron root.",
    "compute": "Enumerate all selections up to rooted symmetry. A root branch has 21 possible leaf-colorings up to symmetry, so there are only 1771 unordered triples across all k. Skip unrooted copies of C. For each distance matrix D use x = D^t·1 and the exact bounds L = min_i (Dx)_i/x_i and U = max_i (Dx)_i/x_i. If bounds stall, isolate the largest characteristic roots exactly.",
    "progress_signal": "U(T) < L(C) is a counterexample: save the selected leaf addresses, t values, and two rational bounds. If every nonconsecutive shape instead has radius at least that of C, the entire height-4 sibling-pair family is ruled out."
  },
  {
    "idea": "Move the sole degree defect from the fringe to the center. Give the root d children, every other internal vertex Δ−1 children, and put all leaves at depth h. Test Δ = 3 through 7, d = 2 through Δ−1, and h = 3 through 5.",
    "why": "At n = 1 + d·Σ_{j=0}^{h−1}(Δ−1)^j, this tree and C have the same degree multiset: one internal vertex has degree d and all others have degree Δ. Only the competitor makes every leaf equivalent. This tests central placement of the defect, not rearrangement of a fixed last level.",
    "compute": "Build C by consecutive breadth-first filling at each matching n. Compute the same rational bounds without storing the distance matrices: for y = Dx, compute y at the root by a depth sum, then use y_child = y_parent + Σx − 2·Σ_subtree(child)x. This costs one linear-time tree traversal per power iteration.",
    "progress_signal": "A triple (Δ,d,h) with U(T) < L(C) specifies the object and certifies the reversal. Comparing the certified gaps as h increases tests whether the central defect becomes more competitive with depth; a narrowing gap alone is not a counterexample."
  },
  {
    "idea": "Change the degree multiset: at Δ = 5 and n = 4k + 2, replace one degree-5 vertex and one leaf of C by two degree-3 vertices. Test k = 7 through 11, giving orders 30, 34, 38, 42, and 46, all beyond the paper's proved range.",
    "why": "Splitting one branching vertex between two sites leaves one fewer peripheral vertex. A competitor could benefit from that change even if consecutive filling is optimal among trees with C's own degree sequence.",
    "compute": "Enumerate every unlabeled tree on k+1 internal vertices as a skeleton. Mark two vertices with target degree 3 and the rest with target degree 5; reject any target below its skeleton degree, then attach leaves to meet every target. This covers the proposed degree sequence exhaustively. Prune when the exact mean row sum 2·Σ_e s_e(n−s_e)/n exceeds U(C), where s_e is one component size after deleting e. Compare survivors by the exact distance-matrix bounds above.",
    "progress_signal": "A marked skeleton and U(T) < L(C) give a reproducible certificate. If every candidate is pruned or certified no better, that excludes the whole alternative degree sequence at all five orders, not merely its breadth-first realization."
  }
]
