[
  {
    "idea": "Extend a four-class obstruction by a fifth class at (c,r,k)=(5,4,2). In each old class use two vertices of each sign. Take the template A→B→C→A with A,B,C→D; follow the template between equal signs and reverse it between opposite signs.",
    "why": "The core has no cycle using one vertex per class: every cyclic order of its four classes traverses an odd number of template edges backwards, but returning to the starting sign requires an even number. The question is whether fifth-class attachments can also prevent two disjoint core paths from closing into a 2-balanced cycle.",
    "compute": "Use a 16×4 Boolean matrix for arcs from old vertices to the fifth class, with row sums 2 and column sums 8. These constraints give both semidegrees 8. Enumerate pairs of disjoint nonempty simple directed core paths P,Q using two vertices per old class in total. For each distinct pair of fifth-class vertices e,f, forbid the four attachment arcs that close e→P→f→Q→e. Deduplicate these SAT clauses by path endpoints.",
    "progress_signal": "The clauses cover every possible 2-balanced cycle: deleting its two fifth-class vertices leaves exactly such a path pair. UNSAT rules out all regular completions of this core. For SAT, publish the matrix and independently verify zero Hamiltonian subsets among all 6^5 two-per-class choices."
  },
  {
    "idea": "Search for incompatible neighborhood pairings at (5,4,2). In each class assign the cyclic label orders 0123, 0132, 0213, 0123 to its four neighbors in increasing class order. For i<j, use positions p,q in the two assigned orders and direct i→j exactly when (q−p−s_ij) mod 4 is 0 or 1.",
    "why": "Each block of arcs from i to j forms an undirected 8-cycle, giving every vertex two outneighbors and two inneighbors per other class. Opposite positions have complementary neighborhoods, but the three different opposite pairings mean no pair in a class is complementary toward every neighbor. This removes the common sign pairing of the antipodal construction.",
    "compute": "Enumerate all 2^10 choices s_ij=2b_ij, then repeat with s_ij=2b_ij+((i+j) mod 2). For each orientation count the two-per-class subsets U with minimum semidegree at least 3. One such U rules out the orientation: every vertex in U has total degree 8, so the semidegree spread is at most 2, within Proposition 2.5's bound of 3.",
    "progress_signal": "A minimum count above zero eliminates both batches. A zero is a shortlist criterion, not a counterexample: save the shifts, verify semidegrees 8, and require the exact sum of Hamilton-cycle counts over all 7,776 subsets to vanish."
  },
  {
    "idea": "Test independently reversed affine lines at (5,5,3). Use vertices (x,y) over F₅ with class x. On each line y=mx+b orient by x′−x in {1,2}, or reverse the whole line. Start with two reversal bits per slope, one for b in {0,1} and one for the other intercepts.",
    "why": "Every cross-class pair lies on exactly one such line, and each vertex gets two arcs in each direction from each of its five lines. Thus both semidegrees are 10. Every line already has a 1-balanced cycle; the possible obstruction is that three disjoint lines cannot be joined, not that balanced transversals are scarce.",
    "compute": "Enumerate the 1,024 bit settings. First test the 50 unions of three parallel lines for Hamiltonicity, stopping at the first witness. For survivors use unrestricted subset DP: for each possible least selected vertex of class 0, store the bitset of reachable path endpoints for each vertex mask using at most three per class. At exactly three per class test for an arc back to the root.",
    "progress_signal": "Failure on all 50 line unions isolates a candidate but does not exclude cycles on other subsets. Only empty closing-endpoint sets for every full-quota mask and root certify a counterexample; retain the ten bits so the orientation and certificate can be reproduced."
  }
]
