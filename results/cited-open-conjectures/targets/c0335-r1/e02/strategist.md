[
  {
    "idea": "At n=77 and Δ=4, one degree-preserving branch swap may erase the smallest reported gap.",
    "why": "The evidence favors the complete tree C, but the breadth-first competitor S with degrees 4 repeated 24 times, then 3, 2, and 51 leaves lost by only 0.124. Swapping whole branches changes which vertices are far apart without changing any degree.",
    "compute": "Try all 2,850 pairs of edges of S. After deleting a pair, exchange the attachment sites of the two outer components on the middle component. Skip isomorphic duplicates. For each resulting T and for C, use x=D^k·1 with increasing k and compare the integer Perron bounds by cross-multiplication.",
    "progress_signal": "U(T)<L(S) would show that breadth-first placement was not optimal for this degree sequence. Only U(T)<L(C) certifies a counterexample; retain the two deleted edges, the two added edges, k, and the separating cross-products."
  },
  {
    "idea": "Just beyond the theorem’s range, a tree with two differently loaded ends of its central edge may beat C without increasing the diameter.",
    "why": "For Δ=5 at n=27–42 and Δ=6 at n=38–62, C has diameter five, the smallest possible. Every diameter-five rival can be described by two short lists, so there is no need to assume either central vertex has full degree or either side is filled consecutively.",
    "compute": "On each side of a central edge, list the number of leaf children of each neighbor other than the opposite endpoint. Enumerate sorted lists of length at most Δ−1 with entries 0 through Δ−1 and a positive entry on each side. Pair lists up to side exchange; filter by order and actual maximum degree. There are at most 462 lists per side. Group equal branches by side, distinguishing branch roots from leaves, and compute exact Perron bounds on the quotient whose entries are distance row sums into each cell.",
    "progress_signal": "A winning pair of lists specifies T completely; report it with U(T)<L(C). If every nonisomorphic rival satisfies U(C)<L(T), diameter five is exhausted at all listed orders, leaving only larger diameters there."
  },
  {
    "idea": "At odd subcubic orders near the full 22-vertex tree, several degree-two vertices on short branches may outperform C’s single degree-two vertex.",
    "why": "At fixed order, losing one degree-three vertex and one leaf permits two additional degree-two vertices. Subdividing a pendant edge lengthens old pairwise distances only for pairs involving that leaf. The uniform binary-growth sweep never tested this tradeoff.",
    "compute": "Enumerate all unlabeled trees of maximum degree exactly three at n=19, 21, and 23, without a diameter filter. Bucket them by their number of degree-two vertices. Discard T when its exact mean distance-row sum exceeds U(C); otherwise compare bounds from D^k·1 by integer cross-multiplication. Resolve persistent overlaps by exact largest-root isolation of the distance characteristic polynomials.",
    "progress_signal": "Record the closest nonisomorphic rival in each degree-two bucket. A parent list and U(T)<L(C) certify a counterexample; strict separation in the other direction for every rival verifies the conjecture at those three orders, not just for the subdivision hypothesis."
  }
]
