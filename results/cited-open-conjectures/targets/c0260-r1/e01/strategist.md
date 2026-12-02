[
  {
    "idea": "Test cubic graphs with three bridges at one vertex. Form each of three lobes by subdividing one edge of K4, K3,3, or the Petersen graph, then join each subdivision vertex to a new common hub. There are ten unordered lobe choices.",
    "why": "Only the (1²,2⁴) conjecture is a counterexample target: [9] settles (1,2⁷), and a graph cannot refute the historical attribution. By [10], a bad component must be cubic with at most 70 vertices: a smaller noncubic component can be extended past 70 by attaching a path, then colored by restriction. These hub graphs have no perfect matching because each odd lobe forces its bridge into any perfect matching.",
    "compute": "For each lobe with its bridge attached, enumerate by SAT all feasible pairs (bridge color, set of induced-matching colors on the two lobe edges at the subdivision vertex). Three signatures fit exactly when the bridge colors are distinct and no bridge with an induced-matching color uses a color in another lobe's recorded set.",
    "progress_signal": "One compatible signature triple rules out that graph. Zero compatible triples identifies a specific lobe choice to certify with its edge list and an independently checked whole-graph UNSAT proof."
  },
  {
    "idea": "Test overlapping local color constraints by replacing a nonempty subset of Petersen vertices with copies of K2,3. At each replacement, attach the three old edge ends bijectively to the three degree-two vertices.",
    "why": "The six internal edges of each copy are pairwise at line-graph distance at most two. Two matchings cover at most four of them, so at least two distinct induced-matching colors are used internally. Every attachment edge sees all six internal edges, leaving it at most two of the four induced-matching colors. An edge between two copies must satisfy both restrictions.",
    "compute": "Represent Petersen vertices as the two-element subsets of {1,2,3,4,5}, adjacent when disjoint. Test the 33 nonempty replacement sets up to permutations of the five labels. For each graph, assign exactly one of six colors per edge; forbid equal colors at line-graph distance one and equal induced-matching colors at distance two.",
    "progress_signal": "A replacement mask and a checked UNSAT proof for its unrestricted formula certify a counterexample. A conflict under only one choice of internal colors does not. Verified colorings for all 33 masks eliminate the family."
  },
  {
    "idea": "Test the 31 cyclically 4-edge-connected snarks of order 44 and oddness four in the Goedgebeur–Máčajová–Škoviera catalogue.",
    "why": "Every 2-factor in these graphs has at least four odd cycles, each requiring an edge outside the two matching colors because those colors must alternate. This tests a global parity obstruction without relying on a bridge or a cyclic three-edge cut.",
    "compute": "For each catalogue graph, select four disjoint induced matchings using conflicts in the full line-graph square. Require the unselected edges to have maximum degree two and to join opposite vertex bits. This is exact: the residual graph is then a union of paths and even cycles, so its edges split into two matchings. Neither matching is assumed perfect.",
    "progress_signal": "A graph6 record and a checked UNSAT proof certify failure. For a SAT result, alternate the residual paths and cycles to recover an explicit coloring; 31 verified colorings rule out this catalogue, not the conjecture."
  }
]
