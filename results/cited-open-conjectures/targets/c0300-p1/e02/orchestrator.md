{
  "action": "deepen",
  "reason": "Search over all vertex weightings rather than betting on a missed edge. Suppressing degree-two paths gives a small exact feasibility test for many planar graphs, including those with slack in the independence bound.",
  "hypothesis": {
    "idea": "A planar cubic kernel with a mixture of direct, once-subdivided, and twice-subdivided edges may impose incompatible overlap constraints on its branch vertices.",
    "why": "Represent each vertex by a measurable set of size 3 in an atomless palette of size 8, with adjacent sets disjoint. For endpoint sets with overlap t, a path of length 1 requires t=0. A length-2 path extends exactly when t≥1: the common complement has size 2+t. A length-3 path extends exactly when t≤2: the two internal sets need disjoint triples from complements of size 5 whose union has size 8−t. Length 4 always extends by choosing a middle triple overlapping each endpoint in at least one unit; longer paths then extend inductively.",
    "compute": "Enumerate loopless planar cubic multigraphs in increasing order of branch-vertex count, allowing parallel edges. Expand edges to lengths 1, 2, or 3 up to symmetry and retain simple triangle-free graphs. Use nonnegative rational LP variables indexed by branch-vertex subsets, with total mass 8 and mass 3 at each vertex; impose the path constraints on pairwise co-occurrence masses. Paths have disjoint interiors, so this test is exact. For any infeasible instance, output its expanded edge list and extract integer weights from the full fractional-coloring dual. Independently compute the maximum independent-set weight A and require 3∑w−8A>0. If none fails, report the largest exhaustively completed kernel order."
  }
}
