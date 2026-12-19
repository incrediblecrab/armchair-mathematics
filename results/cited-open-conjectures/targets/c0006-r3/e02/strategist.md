[
  {
    "idea": "Test whether nonuniform duplication lifts either stored witness to a counterexample at the next path length: (5,7) on 27 vertices or (4,9) on 28.",
    "why": "Replace each vertex by a consecutive blue clique and retain its original colours between cliques. A red monotone cycle cannot use two vertices of one clique, so it would project to a forbidden red cycle in the stored witness. Only the blue path length can spoil the lift, and it may depend on which vertices are duplicated.",
    "compute": "For the 22-vertex witness, exhaust all 65,780 distributions of five extra vertices among its 22 cliques. For the 24-vertex witness, exhaust all 17,550 distributions of four extras. Score each expansion with the interval DP from the log, using max_i L(i,N), not the maximum over both orientations.",
    "progress_signal": "A maximum of at most 6 on 27 vertices or at most 8 on 28 is a hit. Publish the multiplicity vector keyed to the stored witness and independently count both forbidden patterns on increasing tuples. If neither search hits, the two exact minima rule out these lifts."
  },
  {
    "idea": "At (4,10), try four consecutive blue cliques A,B,C,D on B(4,10)=32 vertices, with the two red routes from A to C forced to have disjoint supports.",
    "why": "A red MC4 must use one vertex from each clique. For fixed a in A and c in C, it exists exactly when a and c have both a common red neighbour in B and one in D. Thus opposite-clique edges may all be red, while the four interfaces that matter need not be monochromatic.",
    "compute": "Try clique sizes (8,8,8,8) and (9,8,8,7). Use one SAT bit per interface edge and one selector per pair (a,c): each red two-edge route through B forces the selector true, and each through D forces it false. Enforce blue AP10 avoidance with the interval DP or lazily add a clause on the nine edges of each detected blue AP10.",
    "progress_signal": "A model gives an explicit colouring via four interface matrices. Certify it by checking disjoint red-route supports and zero blue AP10s on increasing 10-tuples. Checked UNSAT excludes only the specified clique-size profile."
  },
  {
    "idea": "Test a downward failure at (7,5): the exact Ramsey number could be 25 rather than the conjectured 26.",
    "why": "Six consecutive blue cliques of size four, with all other edges red, already give avoidance on 24 vertices. Only an unrestricted impossibility proof on 25 is needed. AP5 has a short exact test that makes no structural assumption about the colouring.",
    "compute": "Process vertices e in order. Let S_e be the earlier blue neighbours of e. Maintain F, the union over d<e of S_d with its largest element removed from each set; empty sets contribute nothing. Reject exactly when S_e contains b in F and also contains a<b: membership in F supplies b<c<d<e with bd and cd blue, so ae, eb, bd, dc certify AP5. Use these five-vertex clauses for SAT propagation alongside the red-cycle clause for every increasing 7-tuple.",
    "progress_signal": "A checked LRAT refutation against the unrestricted tuple CNF on 25 vertices, together with the 24-vertex construction, certifies R=25. An avoiding model on 25 rules out this downward hypothesis but does not refute the conjecture."
  }
]
