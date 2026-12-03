[
  {
    "idea": "At (k,ℓ,N)=(5,6,23), look for an avoiding colouring whose longest red increasing path has exactly five vertices.",
    "why": "Rank each vertex by the longest red increasing path ending there. Equal-rank vertices form a blue clique, so each rank holds at most five vertices. Thus 23 vertices require at least five ranks. If five suffice, their sizes must be a permutation of (3,5,5,5,5) or (4,4,5,5,5), and a red MC₅ can close only from rank 1 to rank 5.",
    "compute": "Use SAT with five rank labels and require every red edge to increase rank. Allow all 15 rank-size profiles and arbitrary interleavings; fix no prefix. Forbid a red cycle on each increasing 5-tuple and a blue path in the paper’s orientation on each increasing 6-tuple.",
    "progress_signal": "A 23-vertex mask with zero red cycles among 33,649 tuples and zero blue paths among 100,947 tuples refutes the formula. Checked UNSAT across all profiles would instead prove that any counterexample at this pair must contain a red increasing path on at least six vertices."
  },
  {
    "idea": "Move the linear-order cut inside a duplicated vertex of a stored witness, targeting (5,7,27) and (4,9,28), both at the conjectured value.",
    "why": "Replace each base vertex by a consecutive blue clique on a circle, retaining the base colours between cliques. A red monotone cycle cannot use a clique twice: even across the cut, two of its vertices would be consecutive on the cycle and joined by blue. A red cycle would therefore project to one in the base. Moving the cut preserves this guarantee but can break a blue alternating path.",
    "compute": "For the 22-vertex mask enumerate all 65,780 positive clique-size vectors summing to 27; for the 24-vertex mask enumerate all 17,550 summing to 28. Try every cut internal to a clique: only five or four per vector, respectively. Compute the longest blue AP by interval DP, starting left-to-right and then alternately moving the left and right endpoints inward.",
    "progress_signal": "A longest blue AP of at most 6 or 8, respectively, wins. Publish the size vector and cut, then independently count both forbidden patterns in the expanded mask. Otherwise the exact minimum rules out this entire family at that parameter."
  },
  {
    "idea": "Test the opposite failure direction: R_ord(MC₉,AP₄) may be at most 25, one below the conjectured 26.",
    "why": "Avoiding AP₄ imposes an exact restriction: every blue edge (i,j), i<j, must go to the smallest blue right neighbour of i or come from the smallest blue left neighbour of j. If both tests fail, there are a<i<c<j with blue traversal a,j,i,c; conversely every blue AP₄ violates the rule at its middle edge. Such a blue graph may be too sparse to meet every monotone 9-cycle.",
    "compute": "On 25 vertices encode the two minimum-neighbour tests with prefix ORs, without fixing any colours. Track red increasing paths by endpoint pair and exact edge count up to eight; forbid an eight-edge path whose endpoints are also joined by red. Request a checkable UNSAT proof for the resulting CNF.",
    "progress_signal": "The explicit CNF and a checked UNSAT proof would certify R_ord(MC₉,AP₄)≤25 and refute the formula. A SAT mask at 25 would establish only the conjectured lower bound, not a counterexample."
  }
]
