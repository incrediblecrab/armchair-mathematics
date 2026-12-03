REPORT:

No counterexample. Both constructions are ruled out for every cost-eight optimizer in the specified bag family at \(k=4\).

The exhaustive screen found **72 ordered labelled bag-matrix pairs, all in one orbit** under singleton-bag permutations and arc reversal. A representative has row masks \(P=(11,20,21,20,11)\) and \(Q=(11,11,22,11,20)\): bit \(j\) in row \(i\) denotes \(L_i\to R_j\) in \(P\) and \(R_j\to L_i\) in \(Q\), indexed from zero with the given bag sizes. This 17-vertex seed passed all 834 vertex-deletion checks and had a criticality witness for each of its 74 arcs, but exactly eight vertices had degree pair \((4,4)\).

**34-vertex port join:** Of the 70 labelled splits, 20 preserved criticality for 49 old arcs per half, 40 for 50, and 10 for 52. Even the best split left **22 old arcs dispensable**. The reachability test included shortcuts that restored the arc being tested.

**17-vertex repair:** Of 1,680 oriented defect matchings, 1,200 added four absent entries. Without deletions, all 1,200 matrices passed 4-expansion, but minimality forced 27–30 entries into a matching with only one high-high slot. With one deletion, 9,600 labelled choices retained minimum degree five and at least 17 high endpoints; 9,120 passed expansion, and 4,080 also admitted a matching avoiding low-low entries. None was compatible with minimality: **at least 22 high-high entries were forced, with at most one slot**. Two or more deletions leave at most 93 entries, hence at most \(2(93-5\cdot17)=16\) high endpoints, insufficient to cover 17 matched pairs.

This exhausts the proposed repairs, not the general \((k,k)\)-vertex question.
