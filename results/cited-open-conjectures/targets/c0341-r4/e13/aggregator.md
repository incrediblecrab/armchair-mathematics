[
  {
    "idea": "At k=5, search for a planar chord set on C42 that blocks every independent 20-set of the rim.",
    "why": "This is the cheapest direct search for a unit-weight certificate: there are exactly 441 masks to block, and 5·42−11·19=1. No counterexample is established in the log.",
    "compute": "Assign each candidate chord to neither side or to one side of the rim. Forbid crossings on each side and require a selected chord inside each of the 441 masks. Require at least 10 chords: A≤19 needs an odd-cycle edge cover of size at least 42−2·19=4, hence at least 52 edges. Whenever parity-cover BFS finds an odd cycle shorter than 13, forbid joint selection of its chords and resolve.",
    "progress_signal": "A chord list with side assignments, minimum opposite-copy distance at least 13, and an exact maximum independent set of size A≤19 certifies a counterexample. An exact UNSAT result excludes the entire family."
  },
  {
    "idea": "Price each rooted 6+7 adjacent-hub cap against a square first; use the 68-vertex support H only for the stronger two-face test.",
    "why": "One scalar per rooted cap settles every bare-square pairing. The known palette gives deficit 5/6, but that is an attainable value, not a lower bound. The previous common-rim gluing result does not settle either square construction.",
    "compute": "At total mass 11 and marginals 5, minimize d=5−overlap of the endpoints of the marked two-edge rim path. Use the 521 independent rim masks times three hub states, imposing 5−e/2≤z≤6−e/2 on paired spokes. Two caps attached along 012 and 123 of a square are compatible exactly when their minima sum to at most 1: the deficits determine both triple laws, and the remaining empty-square mass is 1−d₁−d₂. For pairs passing this test, insertion into two faces of H requires matching both full rim-mask distributions to one coloring of H.",
    "progress_signal": "A minimum above 1/2 selects a single cap to use twice. Otherwise, disjoint full boundary constraints on H can still select a candidate. Record the caps and alignments, verify the simple plane union and odd girth, and certify 5W>11A with integer weights and exact maximum independent-set weight A."
  },
  {
    "idea": "Search short flip sequences on 53-vertex seeds obtained by deleting seven long diamond chains from facial H-doubles.",
    "why": "These seeds have 66 edges, so the cover bound forces A≥24 but not A≥25; 5·53−11·24=1. In contrast, the proposed 71-vertex extension of H has at most 86 edges, forcing A≥ceil((71−6)/2)=33 and ruling out its proposed unit-weight witness.",
    "compute": "Glue along facial 13-cycles avoiding the four distinguished 11-edge chains in each copy. Delete seven of the eight chains, retaining their endpoints. Enumerate up to four equal-length path flips, including square/13-face flips, deduplicating by plane isomorphism. Reject nonsimple or short-odd-cycle outcomes. Before exact independence search, discard any graph for which deleting four vertices leaves a bipartite graph.",
    "progress_signal": "The unflipped seeds already color. A successful flip sequence must give odd girth at least 13, an explicit 24-set, and an exact certificate excluding every 25-set."
  },
  {
    "idea": "Glue punctured copies of H along an even 24-cycle, starting with deletion of square edge 01 and odd rotations.",
    "why": "The C13 facial-extension result does not prescribe the correlated laws of two adjacent faces. The first test needs only 12 rotations: the surviving square chords then block opposite alternating rim masks. Unit weights cannot win on the 112-vertex union, so price boundary weights immediately.",
    "compute": "Delete an edge whose incident 13-faces meet exactly in that edge and its ends. Glue the exposed 24-rims, coalescing duplicate edges. After the square-edge cases, allow independent eligible edges and dihedral identifications. For boundary mask M, tabulate each disk's exact maximum off-rim weight fᵢ(M), marking infeasible masks. For identification τ, price A=max_M[w(M)+f₁(M)+f₂(τM)]. Start with uniform off-rim weight, then use unrestricted rational weights before excluding a gluing.",
    "progress_signal": "Record the deleted edges and twist, check odd girth across the seam by parity BFS, and clear denominators of any weights giving 5W>11A. The conditional tables certify A without a whole-graph independent-set search."
  },
  {
    "idea": "Lift near misses by replacing a shortest-odd-cycle hitting set F with private three-edge paths. Use the same exact pricing identity for k=6 facial doubles and flips, and for k=2 Jones-tight seeds.",
    "why": "Pricing stays on the smaller original graph. If old weights have total W and optimum A, give both new vertices on uv weight min(wᵤ,wᵥ), and let C sum these minima over F. The new total and optimum are exactly W+2C and A+C: selecting both old endpoints forfeits enough interior weight to delete the cheaper endpoint, while an old optimum extends for gain C.",
    "compute": "For k=6, start with 123-vertex, A=56 doubles or first flips. Hit every 13-cycle, including separating ones, but leave a longer odd cycle untouched. Prioritize 12-edge hits consisting in the dual of two disjoint three-vertex paths and eight disjoint edges. Enumerate charged endpoints and price old independent sets exactly for 6W−13A>C. For a Jones-tight seed on 3q+2 vertices with A=q+1, unit weights instead require a pentagon hit of size t≤q−2. In the proposed range only q=5,6,7 need testing: the expanded cover bound requires m+2t≥7q, while the nonbipartite triangle-free seed has m≤6q−1.",
    "progress_signal": "An explicit seed, hit set and weights with kW−(2k+1)A>C give the strict certificate via the identity after checking the expanded graph's odd girth. Failure with the prescribed interior weights alone does not exclude other weights."
  },
  {
    "idea": "At k=5, glue two subdivided octahedra along a facial triangle with chain lengths (3,5,5).",
    "why": "Each side has only six branch vertices. This tests a boundary constraint not settled by individual octahedron colorings: three pair overlaps do not determine the triple overlap.",
    "compute": "Choose the nine nonseam lengths independently from {1,2,3,5,7}, rejecting ineligible sides. Use rational masses on 64 branch masks, total 11 and marginals 5. For length 2s require overlap at least 5−s; for length 2s+1 require at most s. Project onto the three seam pair overlaps and the triple overlap, deduplicate identical polytopes, and test intersection under length-preserving seam relabelings. These four coordinates determine the entire seam law, so on intersection the shared paths can be extended once.",
    "progress_signal": "Disjoint polytopes select two explicit length vectors without searching the expanded double. Verify the glued plane graph's odd girth and extract integer weights with exactly repriced 5W>11A."
  },
  {
    "idea": "Replace all six edges of K4 by copies of one rooted first-flip graph P, using terminals five steps apart on a facial 13-cycle.",
    "why": "A single two-terminal optimization decides each replacement. The terminals have shortest odd and even path lengths 5 and 8, so a cycle traversing several copies has length at least 15. Cofacial terminals preserve planarity.",
    "compute": "With marginals 5/11, maximize terminal overlap U over rational colorings of P; skip roots where a known coloring already gives U≥3/22. On four branch vertices, the expected number of selected pairs is at least 20/11−1=9/11, so some pair has overlap at least 3/22. Conversely, an exchangeable law using a singleton with probability 2/11 and a pair otherwise attains 3/22 on every pair. Mixing with the all-or-none law realizes every common overlap up to 5/11, enough to glue copies attaining U.",
    "progress_signal": "U<3/22 is decisive; failure of a particular cycle map is not. Specify P and the terminals, verify the assembled graph, and certify 5W>11A by exact pricing conditioned on the four branch vertices."
  },
  {
    "idea": "At k=6, test coupled arc-hub disks, starting with a four-hub square seam before matching full C15 rim laws.",
    "why": "The square seam has only two free overlap coordinates. The costlier three-hub variant instead introduces an inner tight 15-cycle: its three hub-pair overlaps are each at most 2 but sum to at least 5 at palette mass 13. Neither test is settled by a fixed rim palette.",
    "compute": "For the square, split C15 into arcs 3,4,4,4, put one hub per arc, and join successive hubs by edges. For the triangle variant use three five-edge arcs and length-five hub connections. At each attachment use paired lengths e,15−e with even e from 2 to 14. Consecutive entries within an arc must sum to 14 or 16; enforce this also across shared endpoints joined by a unit hub edge. Use joint rim/hub mask masses totaling 13, marginals 6, and spoke overlap in [6−e/2,7−e/2]. For square gluing intersect opposite-pair deficit polygons after a quarter-turn; for triangular disks glued along C15 match every rim-mask mass across the twist.",
    "progress_signal": "An empty exact intersection selects profiles and a twist. Check simplicity, the embedding and odd girth at least 15 on the expanded union; require integer weights with 6W>13A after exact repricing."
  },
  {
    "idea": "Lift a 123-vertex near miss to k=6 by subdividing each edge of a cut D once, starting with 22-edge cuts.",
    "why": "Unlike a three-edge replacement, this changes chain parities while preserving every cycle parity. At size 22 the candidates come from dual 2-factors; the resulting 145-vertex graph has A≥67, missing a unit-weight certificate by at least one.",
    "compute": "Enumerate dual spanning 2-factors, prioritizing those with an odd component. Reject cuts missing any 13-cycle, verify the subdivision's odd girth, and apply the maximum-average-degree screen before pricing. For old weights w and new weights s, compute A exactly as the maximum over independent X in G−D of w(X) plus the sum of sᵤᵥ for cut edges with both endpoints outside X. Use these constraints in the unrestricted rational weight LP; larger cuts are a second stage.",
    "progress_signal": "Record the base graph, cut and scaled integer weights only if the conditional maximum certifies 6W>13A. Hitting just the 22 facial cycles is insufficient."
  },
  {
    "idea": "Fill the three inner faces of a subdivided K4 wheel with independently aligned copies of H.",
    "why": "Length-four spokes and length-five rim edges give three inner 13-faces. A map to C11 would force the majority step signs of each pair of spokes, read outward, to be opposite, which is impossible for three spokes. This defeats the known map-extension argument, not fractional colorability; the three independent face alignments make this a lower-priority search.",
    "compute": "Enumerate faces and dihedral identifications up to wheel symmetry. Use nonuniform weights: the 190-vertex, 222-edge graph has A≥87 for unit weights. For each disk tabulate its maximum off-boundary weight Dᵢ(M) conditional on boundary mask M. Price the union exactly by maximizing w(J)+ΣᵢDᵢ(J∩Cᵢ) over independent sets J of the subdivided wheel, counting shared vertices only in w(J).",
    "progress_signal": "A successful alignment triple must pass the global parity-distance test and yield integer weights with 5W>11A from the conditional tables. The cycle-map obstruction alone is not a hit."
  }
]
