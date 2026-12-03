[
  {
    "idea": "Test the first spill into a new root branch while keeping both the degree sequence and the level sizes fixed.",
    "why": "When one branch is full and the next contains just one pair of deepest leaves, that pair is far from most other deepest leaves. Redistributing pairs could lower the Perron root even if it increases the sum of all distances.",
    "compute": "Start with the 46-vertex complete degree-3 tree of depth 4. Mark k of its 24 leaves and attach two children to each marked leaf. The complete comparator C marks the first k leaves in left-to-right order. Start with k=9 and 17, just after branch spills, then test all k. There are only 1,771 masks across all k up to rooted symmetry: start with two leaf colors, take unordered pairs three times, then take unordered triples.",
    "progress_signal": "For each distance matrix D, use positive integer vectors x=D^j·1. The minimum and maximum of (Dx)_i/x_i bound its Perron root. A mask T with an upper bound strictly below C's lower bound is a counterexample; report the mask and the two exact fractions."
  },
  {
    "idea": "Test whether one or two extra internal vertices improve on the complete tree just beyond the paper's order bound.",
    "why": "The complete tree uses the fewest internal vertices possible. Changing which parents are full cannot test whether saturation itself is the mistake. Extra partially filled parents can distribute the first depth-3 leaves among more branches.",
    "compute": "For Δ=4,5,6 and Δ²+2 ≤ n ≤ Δ²+2Δ, put k₀=ceil((n−2)/(Δ−1)). For k=k₀+1 and k₀+2, enumerate nonincreasing degree lists Δ=d₁ ≥ … ≥ d_k ≥ 2 with sum(d_i−1)=n−2; append n−k ones. Build one tree per list in breadth-first order, assigning the root the next d₁ vertices as children and each subsequent vertex the next d_i−1. Discard a tree if its exact mean distance-row sum already exceeds the complete tree's certified upper bound.",
    "progress_signal": "A winning degree list specifies the whole competitor without an edge list. Certify it with strictly separated integer-vector bounds against the complete tree at the same (n,Δ). If every list is excluded, that rules out these degree changes under breadth-first placement, not under arbitrary placement."
  },
  {
    "idea": "Look for a reversal after repeatedly filling every vacant degree slot of a small noncomplete tree.",
    "why": "Filling slots adds more descendants at low-degree seed vertices than at hubs. A seed that loses at its original order could win once distances between those descendants dominate. The same operation preserves completeness, giving a matched comparator at every round.",
    "compute": "For Δ=4,5, enumerate nonisomorphic seeds on 8–10 vertices with maximum degree Δ. In each round attach Δ−deg(v) new leaves to each existing vertex v simultaneously. Compare each seed with the complete seed of the same order after t=2,4,8 rounds. Avoid expanding the tree: keep each seed vertex separate and group its new descendants by depth. On these cells compute Dx by subtree sums: across a parent-child edge, the child value equals the parent value plus total weight minus twice the child's subtree weight.",
    "progress_signal": "Report a seed edge list, Δ, and t for which the lifted competitor's upper bound is below the lifted complete tree's lower bound. Positive integer vectors on the cells lift to vectors on the actual vertices, so the componentwise inequalities certify the original distance matrices, not an approximation."
  }
]
