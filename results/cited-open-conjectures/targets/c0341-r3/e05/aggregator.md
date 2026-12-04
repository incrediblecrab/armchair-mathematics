[
  {
    "idea": "Split two weight-one terminals of the k=3 reference icosahedron before searching more general branch splits.",
    "why": "This gives 1,125 planar candidates with fixed weights and a one-unit winning margin. It changes adjacency, so the previous subdivision-length searches do not exclude it. No strict certificate is known.",
    "compute": "At each chosen terminal, split its five incident paths into consecutive groups of two and three and join their endpoints by a length-5 path. Give all six connector vertices weight one, so W=40. Check odd girth, then compute A over 2^14 terminal masks by maximizing on each private path conditional on its endpoints. If the fixed weights miss, prioritize near misses for exact fractional pricing, then try one to three splits with connector lengths 1, 3, or 5.",
    "progress_signal": "A specific pair of splits with odd girth at least 9 and A<=17 wins: 3*40-7*17=1. A fixed-weight miss excludes only those weights."
  },
  {
    "idea": "Use K4 to test the overlap forced by deleting one edge of a near-tight k=3 graph.",
    "why": "One rational optimization on a single piece decides the entire six-copy construction, including feasibility at every fold denominator. This is cheaper than pricing the assembled graph.",
    "compute": "Delete xy from the reference icosahedron or a sharp graph of depth 2 through 5. On independent sets of the resulting piece, maximize the mass U containing both ports, with total mass 7 and every vertex marginal 3. Replace each K4 edge by this piece. The ports are cofacial, and a cycle crossing pieces uses at least three port-to-port paths of length at least three.",
    "progress_signal": "U<5/6, certified by a rational dual, wins: four terminals of marginal 3 in mass 7 need total pair overlap at least 12-7=5. Conversely, U>=5/6 excludes the candidate: interpolate with the undeleted graph's zero-overlap law, then glue using mass 5/6 on each terminal pair and 1/2 on each singleton."
  },
  {
    "idea": "Search overlapping three-terminal hub constraints, starting with the capped k=3 pentagonal bipyramid.",
    "why": "The first search has only 8^5 profiles and 128 terminal masks. The hubs constrain the union of three color sets, which the previous pairwise path tests do not measure.",
    "compute": "Cap faces p01, p12, q23, q34 with unit spokes to their corners; give their sides length 2 and vary the other five edges over 1 through 8. Filter by odd girth. Use rational terminal-mask masses totaling 7 with marginals 3, the path overlap inequalities, and mass at least 3 disjoint from each capped triple. Next try k=2 icosahedral {2,3}-labelings with all-length-2 faces capped, using total 5 and marginals 2. Skip uncapped profiles and 3-colorable length-3 skeletons: assigning {1,2}, {2,3}, {1,3} by class extends every path and cap. This also eliminates the proposed k=2 octahedral cap search.",
    "progress_signal": "A profile feasible before adding the triple constraints but rationally infeasible afterward isolates a genuine hub obstruction. Publish the labels and verify the resulting separating weights by exact path-and-hub pricing."
  },
  {
    "idea": "Put complementary even and odd paths on every edge of the k=3 octahedron.",
    "why": "Each edge now imposes both ends of an overlap interval. The search has 4^12 labelings before symmetry reduction but only 64 variables per terminal-law LP.",
    "compute": "On each edge choose p in {1,2,3,4} and use private paths of lengths 2p and 9-2p. Reduce by octahedral symmetry and reject short odd cycles, including cycles that traverse several path pairs. On the six terminals use rational mask masses totaling 7 with marginals 3. For edge overlap r impose p-1<=3-r<=p. Clearing denominators and extending each path independently makes this test exact.",
    "progress_signal": "An eligible infeasible interval system merits extracting integer vertex weights. The twelve labels and an exact maximum independent weight over the 64 terminal choices certify a hit only if 3W>7A."
  },
  {
    "idea": "Couple four one-deficit pieces through three ports per piece on a tetrahedral scaffold.",
    "why": "Only 16 global port assignments need testing. Prefer this to the proposed central block with four full C9 seams, which cannot win with its stated weights: in an optimal reference coloring, a rim trace has size below four with probability at most 1/10, while each prescribed adjacent empty pair occurs with probability 2/15. Thus every size-four rim trace extends to a local maximum. In the central block each face misses size four with probability at most 1/16 under an optimal coloring, so some central maximum attains four on all faces.",
    "compute": "Use two copies of the reference graph induced on its 30 positive-weight vertices and two sharp graphs of depths 2 through 8. In each choose three distinct cofacial ports. Tabulate the exact maximum weight for each of the eight port masks and deduplicate identical tables up to port permutation. Identify the ports with tetrahedral face corners without adding scaffold edges. Sum weights at identifications and maximize the sum of four table entries over the 16 corner masks.",
    "progress_signal": "If no corner mask attains all four local maxima, check odd girth on the assembled graph. At odd girth at least 9, losing one unit gives 3W-7A>=7-4=3; the port triples and four tables certify the loss."
  },
  {
    "idea": "Test opened sharp pieces across even seams, starting with C12 at k=2 and then C16 at k=3.",
    "why": "These seams were not covered by the heptagonal fixed point. Each disk table is reusable across every partner and twist; the seams have only 322 and 2,207 independent masks, respectively.",
    "compute": "At k=2 open two depth-2-through-5 sharp graphs by deleting an edge shared by two facial C7s whose union exposes a simple C12. For each eligible twist maximize f1(S)+f2(twist(S))-|S|, using exact post-deletion trace maxima. If unit weights miss and no shared integral coloring law is found, test rational disk laws with equal mass on every seam trace. At k=3 open the 30-positive-vertex reference piece and a depth-8 sharp piece analogously along C16; use seam weight two, so no |S| subtraction is needed. Check odd girth after gluing.",
    "progress_signal": "The k=2 unit threshold is A<=2(d1+d2)-4. The k=3 threshold is A<=37 at W=88. For a fractional-law failure, extract weights and reprice with the same trace tables computed for those weights."
  },
  {
    "idea": "Change adjacency inside cavities of sharp graphs and use maximum-set traces to choose the changes.",
    "why": "Reweighting the original graphs is excluded, but a single lost independent vertex after resewing suffices. Trace hitting avoids enumerating chord sets that cannot possibly win.",
    "compute": "At k=3 and depths 4 through 10, delete the shared edge of two 9-faces exposing a simple C16. Tabulate post-deletion maxima by exact boundary mask. Seek noncrossing opposite-parity chords hitting every mask of value at least 3d+1, pruning short odd cycles. Escalate from one cavity to two face-disjoint cavities or successive diameter exchanges. The same test applies after deleting a branch vertex at depth 8, now hitting every size-25 trace. Skip unit-weight cases covered by the reported core exclusions.",
    "progress_signal": "For resewing without vertex loss, an eligible A<=3d gives score at least 6. For the puncture, A<=24 on 57 vertices wins. Record the move sequence, final odd girth and exact maximum; blocking only pre-deletion maximizers is insufficient."
  },
  {
    "idea": "Repair a k=2 reference seed to odd girth 9 by minimizing the exact weighted cost of hitting its 7-cycles.",
    "why": "This ranks repairs by their effect on the certificate rather than by the number of edges changed. Replacing uv by a length-3 path with both new weights c=min(w_u,w_v) increases W by 2c and A by exactly c, costing precisely c in the k=3 score.",
    "compute": "In the k=2 reference expand the second internal vertex from the lower endpoint on paths 5, 17 and 25 using the k=2 sharp move. Enumerate inclusion-minimal edge sets F hitting every 7-cycle. For each F branch on its cheaper endpoints and optimize 3W-7-sum(c_e) with nonnegative rational weights and every old independent-set weight at most 1. Subdivide the selected edges and reprice any positive result exactly.",
    "progress_signal": "A repair cost strictly below the seed's verified surplus 3W-7A yields a witness. Publish F, the weights and the repaired maximum A+sum(c_e); a positive surplus before repair alone is not evidence against the conjecture."
  },
  {
    "idea": "Search for nonuniform separators after dual-matching stretches of k=2 sharp graphs.",
    "why": "Every candidate is eligible and exactly one unit short under unit weights. Unlike a general length search, no work is spent optimizing an already excluded unit certificate.",
    "compute": "Generate depth-8 plane sharp graphs at k=2. For each perfect matching of the face dual, replace its eight primal edges by length-3 paths, prioritizing stretches crossing a recursive separating quadrilateral twice. Every odd cycle meets the matched edges oddly by summing face boundaries on one side, so odd girth rises to 9. Deduplicate the resulting graphs and test rational independent-set masses totaling 7 with vertex marginals 3.",
    "progress_signal": "All candidates have W=58 and unit A=25, so a feasible law has exact deficit budget sum((25-|I|)x_I)=1. Use that identity for pricing, not to discard smaller sets. Only an explicit matching and repriced nonuniform weights with 3W>7A constitute a hit."
  },
  {
    "idea": "Use planar branched covers to remove short odd cycles, trying two sheets before four.",
    "why": "This tests graphs outside the base subdivision searches, but exact pricing is substantially more expensive: the lifts have 24 or 48 branch terminals. Skip any repaired base already certified fractionally colorable at 7/3, since its coloring pulls back.",
    "compute": "For the two-sheet lift of the k=2 reference, choose two nonadjacent faces and cross sheets along a dual path between them. Add two to an inclusion-minimal set of edge lengths hitting every base 7-cycle not separating the faces. For the four-sheet variant, use three disjoint short odd faces with nonzero two-bit face flips 01, 10, 11 and zero flip elsewhere. The connected orientable lift has Euler characteristic 8-6=2. Check odd girth on the lift itself. Average dual weights over sheet translations and price independent weight by terminal branching and conditional path maxima.",
    "progress_signal": "Retain only a specified base length vector, branch faces and flips with verified lifted odd girth at least 9 and 3W>7A on the lift. Eliminating the short facial cycles or separating the base graph is not enough."
  }
]
