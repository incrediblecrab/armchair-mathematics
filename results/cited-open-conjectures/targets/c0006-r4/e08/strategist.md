[
  {
    "idea": "Test (k,ℓ,N)=(9,5,34) by ordering the edges of a 4-regular multigraph F on 17 vertices. Colour two edge occurrences blue if they share an endpoint, red otherwise.",
    "why": "The conjectured threshold 34 is exactly the edge count of F, and nine pairwise disjoint edges are impossible. A simple F gives 102 blue pairs, exceeding the AP₅-free bound of 96; each doubled edge removes one from that count. This identifies which multigraphs are worth ordering.",
    "compute": "Take F as the union of the cycle (0,1,…,16) and a second copy with one, two, or three of the successive swaps (1,2), (7,8), (12,13) applied. Try one 300-second order-SAT run per graph. For every oriented simple blue path x₁,…,x₅, forbid x₁<x₃<x₅<x₄<x₂. For each candidate order, find red increasing eight-edge paths with a red closing edge by dynamic programming and forbid the offending orders.",
    "progress_signal": "A surviving permutation of the 34 named edge occurrences specifies the entire counterexample. Independently check it for zero blue AP₅ and zero red MC₉; UNSAT excludes only the specified multigraph."
  },
  {
    "idea": "Test for a downward failure at (3,14): prove forcing on 32 vertices rather than the conjectured 33 by rooting at a large blue clique.",
    "why": "The alternating-edge bound gives at least binom(20,2)=190 red edges, so some vertex has red degree at least 12. Its red neighbourhood is a blue clique, hence its degree is exactly 12 or 13. Just two outsiders in the first case, or one in the second, suffice to test an AP₁₄ using the entire clique.",
    "compute": "Run separate exact SAT instances for degrees 12 and 13. Name the clique vertices in order; name the outsiders in order and encode their nondecreasing gaps in the clique, leaving the root's position free. For every possible placement of the required one or two outsiders, require a red edge on the left-first AP₁₄ traversal. Enforce all triangle constraints and separate remaining AP₁₄ copies, conditioning each cut only on the relative order it uses.",
    "progress_signal": "A checked UNSAT proof eliminates a whole degree case without restricting the colouring. Checked proofs for both cases certify R(3,14)≤32. A satisfying 32-vertex mask is instead evidence for the conjectured lower bound, not a refutation."
  },
  {
    "idea": "Test (6,7,33) by joining two independently chosen intervals from the logged (6,6,27) witness, with every edge across the cut free.",
    "why": "Each half already avoids both targets because AP₇ contains AP₆. Every monotone cycle meeting both halves uses exactly two cross edges: the increasing edge across the cut and the closing edge. Thus preventing red cycles costs only binary clauses, while allowing changes far from the block boundaries frozen in the triples experiment.",
    "compute": "Take intervals of lengths 16 and 17 as separate ordered copies. Try prefix/suffix, suffix/prefix, and centred intervals. On the 272 cross-edge bits, enumerate increasing 6-tuples: whenever the internal cycle edges are red, forbid the two cross edges from both being red. Enumerate increasing 7-tuples in left-first alternating order: whenever all internal path edges are blue, require at least one cross edge red.",
    "progress_signal": "A satisfying cross-edge matrix plus the two interval indices reconstructs a 33-vertex witness for direct tuple checking. A 16+16 completion is a useful 32-vertex near miss; UNSAT for a chosen pair excludes only that splice."
  }
]
