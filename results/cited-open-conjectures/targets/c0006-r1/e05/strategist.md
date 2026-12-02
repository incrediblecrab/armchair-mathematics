[
  {
    "idea": "At (5,7), look for a 27-vertex avoider whose vertices form five blue cliques around a circle, with the linear order cut inside a clique.",
    "why": "A red MC₅ must use exactly one vertex per clique: two selected vertices in the same clique would be consecutive around the cycle. Edges between non-neighbouring cliques can therefore all be red. Moving the cut preserves every red-cycle constraint but changes which blue paths are low-first.",
    "compute": "Start with cyclic clique sizes (6,5,5,5,6). Only the 146 edges between neighbouring cliques are variables. Forbid the 4,500 red transversals once. For each of the 27 cuts, forbid blue seven-tuples along ranks 1,7,2,6,3,5,4. Reuse the red clauses; discard blue-path clauses already satisfied by a fixed red edge.",
    "progress_signal": "A model with independently verified counts of zero red MC₅ and zero blue AP₇ refutes the conjecture at C=27. Checked UNSAT for every cut excludes this size pattern, not other five-clique partitions."
  },
  {
    "idea": "At (3,13), interleave two 15-vertex sides whose internal red edges are matchings, then choose the cross edges to block blue AP₁₃.",
    "why": "Across two red pairs, either perfect matching can be red without creating a triangle: a triangle would need a vertex red-adjacent to both ends of an opposite pair. This gives independent cross-edge choices rather than a fixed triangle-free block graph. The internal matching is chosen to obstruct paths even after two vertices are omitted.",
    "compute": "On each side set Lᵢ=i and Hᵢ=16−i. Colour LᵢHₛ₍ᵢ₎ red for s=(1,3,2,4,7,6,5); all other internal edges are blue. First check the 105 internal 13-tuples. Across each pair of matched pairs choose one red perfect matching; across a singleton and a pair choose one red edge; join the two singletons in red. This leaves 63 bits. Test interleavings that take alternating runs of 15, 3, or 1 vertex from each side. For each SAT assignment, find a low-first blue AP₁₃ by interval DP and add its blocking clause, or certify none exists.",
    "progress_signal": "A surviving assignment gives an explicit colouring on C=30; publish its interleaving and bits and independently count both forbidden graphs. If a shuffle is UNSAT, its blocking clauses give a checkable exclusion for that shuffle."
  },
  {
    "idea": "Test for downward failure at (7,5) on 25 vertices by eliminating the last vertex exactly, without fixing any prefix edges.",
    "why": "In a 24-vertex prefix, mark b dangerous if some b<c<d has bd and cd blue. Appending vertex 25 creates a blue AP₅ exactly when two of its blue neighbours satisfy a<b with b dangerous: the traversal is a,25,b,d,c. Thus only the least blue neighbour can be dangerous. This restriction applies to every colouring, not just the height-seven grids.",
    "compute": "Encode an unrestricted avoiding prefix. Mark each pair x<y joined by an increasing red path on exactly six vertices as a threat. Branch on the least blue neighbour a of vertex 25, also allowing no blue neighbour. In branch a, every vertex below a and every dangerous vertex above a must be red to 25; all others can safely be blue. The branch extends exactly when its forced-red set contains no threat pair. In particular, two disjoint threats among dangerous vertices rule out every branch at once.",
    "progress_signal": "A checked UNSAT proof covering all branches gives R_ord(MC₇,AP₅)≤25<26, a downward refutation. A model instead gives a 25-vertex avoider and rules out downward failure at this parameter."
  }
]
