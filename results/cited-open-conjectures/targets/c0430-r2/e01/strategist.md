[
  {
    "idea": "Two exceptions on one side of the bipartition. Test t=57,63,69 first, with every vertex of A={even-indexed u, odd-indexed v} colored and just two vertices of B=V\\A colored.",
    "why": "The reported optima favor the bound: the excess over 6t is 4 at t=3 and 6 at t=9,15,...,51. Thus 57 is the first untested parameter. It suffices to search for weight exactly 6t+2: coloring an additional empty vertex cannot invalidate an assignment.",
    "compute": "Encode the three colors as the nonzero two-bit vectors. Three nonzero vectors are distinct exactly when their XOR is zero. Form the binary adjacency matrix M with rows B and columns A. If M is invertible, scan pairs h,k of B vertices: a pair works exactly when columns h,k of M inverse have bitwise OR equal to all ones. Those columns give the two color bits on A. If M is singular, delete rows h,k and test whether two kernel vectors together cover A.",
    "progress_signal": "A covering pair gives an explicit assignment: color h and k with 1 and leave the rest of B empty. Export both indexed label arrays and independently check the nonzero count and every empty vertex's neighborhood. At t=57 the certificate must have 344 colored vertices and 340 empty vertices that each see {1,2,3}."
  },
  {
    "idea": "A single empty vertex x on the otherwise colored side may release three neighborhood constraints at a net cost of only two colors.",
    "why": "All three neighbors of x must be colored. At weight 6t+2 these are exactly the colored vertices on the opposite side. Unlike the two-exception hypothesis, this permits three failed constraints on the original bipartition, provided they all meet at x.",
    "compute": "For t=57,63,81 test x=u_0 and x=v_0; rotations cover every other center. Call the side containing x A. Build a graph on A\\{x} by making N(y) a triangle for each y outside A and outside N(x). Test proper 3-colorability by exact SAT, fixing one triangle to colors 1,2,3 to remove color permutations.",
    "progress_signal": "A proper coloring extends directly: give the three vertices of N(x) distinct colors and leave x and all remaining opposite-side vertices empty. Check the resulting arrays on P(6t,t). UNSAT for both centers excludes every such assignment at that t."
  },
  {
    "idea": "Two exceptional spokes may allow a larger region to switch which bipartition side is empty. Search for at least two empty vertices on each side, the case not covered above.",
    "why": "Every spoke needs a colored endpoint, so weight 6t+2 means exactly two spokes are doubly colored. Whether the remaining spokes can support a change of side can be decided before searching any colors.",
    "compute": "For t=57,63,69 rotate the double spokes to indices 0,d with 1<=d<=3t. On each remaining spoke let b_i=1 if its empty endpoint is in A, otherwise 0. For intact pairs impose b_even<=b_odd across outer edges and b_odd<=b_even across inner edges; these inequalities exactly forbid adjacent empty vertices. Collapse strongly connected components of the implication digraph. Enumerate monotone component labelings having at least two spokes of each bit. For each, test 3-colorability on the colored vertices after making every empty vertex's neighborhood a triangle.",
    "progress_signal": "If no qualifying component labeling survives, that spoke separation is excluded without a color search. A surviving labeling is not yet a counterexample: retain t, d and the full color arrays only if all original modular neighborhoods pass and the weight is 6t+2. A timeout is inconclusive."
  }
]
