[
  {
    "idea": "A planar subgraph of the generalized Petersen graph GP(7,2) may retain its fractional obstruction after losing its unweighted one.",
    "why": "GP(7,2) has 14 vertices and independence number 5, so uniform weights give 14/5 > 8/3 before planarization. Deleting edges creates new independent sets, but nonuniform weights might keep all of them below the required weight. A hit would refute the conjectured extension, not the historical claim that it was conjectured.",
    "compute": "Use vertices a_i,b_i modulo 7 and edges a_i a_(i+1), a_i b_i, b_i b_(i+2). Test inclusion-minimal edge deletions D of size at most four making the graph planar, up to symmetry. Enumerate maximal independent sets of G=GP(7,2)-D and solve the rational LP maximizing sum(w_v) subject to w_v >= 0 and w(I) <= 1 for every listed set.",
    "progress_signal": "For an optimum above 8/3, publish D and the weights scaled to integers. Verify by a separate scan of all 2^14 subsets that 8 max_I w(I) < 3 sum(w_v). If every optimum is at most 8/3, monotonicity rules out every planarization by at most four edge deletions."
  },
  {
    "idea": "A tight Hamiltonian graph on n=8k vertices may have a vertex that belongs to no maximum independent set.",
    "why": "If alpha(G)=3k, a distribution meeting demand 3/8 must use only sets of size 3k: its expected size is at least 3k. A single vertex omitted by all such sets disproves the extension even though the independence bound holds with equality.",
    "compute": "Start with k=1,2. On the labeled cycle C_(8k), use SAT to choose a matching of chords, each drawn inside or outside. Forbid alternating endpoints on the same side and chords of cyclic distance two; these constraints ensure planarity, subcubic degree and triangle-freeness. Require a chosen chord inside every cycle-independent (3k+1)-set and every cycle-independent 3k-set containing vertex 0.",
    "progress_signal": "A satisfying chord list gives a particularly short certificate: give vertex 0 weight 2 and every other vertex weight 1. Enumerate independent sets to verify maximum weight at most 3k, while total weight is 8k+1. An UNSAT result excludes this omitted-vertex mechanism at that order, not other fractional obstructions."
  },
  {
    "idea": "Two individually feasible planar pieces may require incompatible inclusion patterns across a three-edge cut.",
    "why": "Join two triples of terminals by a matching. Both sides cannot select at least two terminals simultaneously. Thus even when every vertex separately can receive probability 3/8 in its own piece, the two local distributions need not fit together.",
    "compute": "Make pieces by deleting a degree-three vertex from each triangle-free cubic polyhedron on at most 16 vertices, and from K4 with two opposite edges each replaced by a three-edge path. Its former neighbors are cofacial terminals. Enumerate all local independent sets. Among feasible pieces, retain the eight with largest rational minimum of P(at least two terminals selected) under demand 3/8. Test all pairs and terminal matchings: couple their eight boundary-mask probabilities, allowing joint mass only on masks disjoint under the matching. Each matching has a planar gluing.",
    "progress_signal": "Two local minima summing to more than one immediately flag a hit; the full coupling LP can detect incompatibility even without that signal. For an infeasible pair, output the glued edge list and integer separating weights. Certify the global maximum weight by tabulating each side's maximum for each exact terminal mask and maximizing the sum over compatible masks; require eight times that maximum to be strictly below three times the total weight."
  }
]
