[
  {
    "idea": "Partially expand the sharp 16-rim, first at {0,1,2}, then at {0,1,2,4,5,6}. Replace each selected vertex by a hexagon with three ports, one joined to each opposite pair; attach the former neighbours to distinct ports.",
    "why": "These are two cheap seeds with a packing lower bound that survives the surgery. In a B-free lobe, all three ports must be A: no single vertex hits all its pentagons, only ports can share A, and each port lies on a pentagon containing neither other port. Adjacent lobes therefore cannot both be B-free. The second seed forces B into at least four distinct lobes.",
    "compute": "Here and below A and B have radii 2 and 3. Use an intact-graph CNF: exactly one colour per vertex, and a clause forbidding each distinct pair from sharing colour c whenever its graph distance is at most r(c), with radii (1,1,2,3). Test both seeds without an upper bound on B; then vary the expanded subset up to rim symmetry.",
    "progress_signal": "Record the minimum feasible |B| for each colourable seed. Only a checked refutation of the unrestricted CNF, with the expanded subset specified, is a counterexample."
  },
  {
    "idea": "Test the 28 noncyclic three-sheet Petersen lifts preserving three copies of Q = KG(5,2) minus {12,34}. On seams 12→35, 12→45, 34→15, 34→25 use permutations id,a,b,c; all other edges preserve sheets. Start with a=(01), b=(02), c=(021).",
    "why": "Only 28 small joins are needed: 168 triples generate S3, modulo six simultaneous sheet relabellings. The seed is not a pentagon expansion: (12,0) lies on no lifted pentagon. Thus neither the cyclic-cover result nor the six-pentagon census settles it.",
    "compute": "Use six variables: each Q chooses one of its 108 colourings, and each remaining 12–34 edge chooses one of 12 ordered unequal colour pairs. Filter assignments within and between blocks using distances through depth three in the assembled 30-vertex graph.",
    "progress_signal": "Count full compatible tuples, not just surviving individual core states. An empty join identifies a specific triple for an independent intact-CNF refutation; one verified tuple clears a triple."
  },
  {
    "idea": "Merge the double-seam ring searches. Let C be the bare sharp 14-cap, Q the eight-vertex Petersen core, and D the sharp 22-vertex join with 0–10 and 6–7 cut. Test C,C,Q and D,D,Q over port orders. Also alternate C and Q for even k≥2 cap–core pairs: send 1,3 to 35,15 of the current Q and 9,8 to 45,25 of the next Q, swapping the latter targets at the final seam only.",
    "why": "The sharp count of 20 used a single neighbour for all four ports. A ring requires one local colouring to satisfy both neighbours. Start with the 36-vertex C,C,Q ring and the 44-vertex twisted seed before enlarging the word search.",
    "compute": "Retain jointly attainable four-port profiles p(c)=min(r(c),distance to colour c), using r(c) for absence. Across each seam require p(c)+1+q(c)>r(c). For every internally adjacent pair of ports, forbid B on both external mates: seam–edge–seam is the only possible two-seam conflict. For the alternating family form normal and reversed 108-by-108 Q-to-Q extension matrices M,N and iterate odd Boolean powers of M until repetition.",
    "progress_signal": "A failed ring has zero closing states: in the twisted family this means a zero diagonal throughout M^(k−1)N for a particular even k. Retain the word, port orders and intact-CNF proof; lack of a common state across different products is not failure."
  },
  {
    "idea": "Decide both cycle-plus-transposition Petersen lift families for every n≥3 by one-exceptional-block transfers. Move edge e by the n-sheet cycle and f by (01), leaving all other edges fixed. Use both proposed placements: (e,f)=(12→34,13→24) in KG(5,2), and the consecutive outer-to-inner spokes at positions 0 and 1.",
    "why": "The pentagon-preserving spoke proposal and the disjoint-edge proposal have the same finite calculation even though the edge placements differ. Only sheets 0 and 1 are exceptional, so there is no need to search increasing sheet numbers individually.",
    "compute": "Combine sheets 0 and 1 into a two-port block D, retaining their internal e-link and both crossed f-links. Every other block is L=Petersen−e. Form Boolean transfers from jointly attainable capped port profiles and single-seam compatibility. Both blocks have nonadjacent terminals. First check whether D's transfer contains a known ring generator; otherwise iterate T_D T_L^(n−2) from n=3 until the power repeats.",
    "progress_signal": "A nonzero diagonal entry closes that lift. Repetition with every product closing clears all n for that placement; a diagonal-free product supplies an explicit n for an intact-graph refutation."
  },
  {
    "idea": "Test local replacements in pentagon expansions. First insert opened triangular prisms on the six links of the K6 triangles 034 and 125, using rows 13524/02345/01345/01425/01235/01234 and the last-row variant 01324. Then use the sharp six-pentagon skeleton: replace vertices 0 and 5 by thetas with path lengths 2,3,3, or insert one bare sharp cap into each triple bundle 05 and 23 by cutting two links per bundle.",
    "why": "The two prism seeds are cheapest and have a concrete alternative to test: a B-free opened prism needs A on both terminals, but it may use B instead. The theta and cap variants preserve local odd cycles while changing which ports can hit them; the old seven-hit minimum cannot be carried over.",
    "compute": "Run the unrestricted intact CNF on the two 66-vertex prism seeds, then on the 34-vertex theta wirings (5!² labelled choices) and 58-vertex cap wirings (5,184 choices). For each theta use paths s–u–t, s–v–w–t, s–y–z–t with ports u,v,w,y,z. Deduplicate assembled graphs before solving.",
    "progress_signal": "Count surviving joint assignments on the unchanged pentagons. Zero warrants a checked refutation with the rows, retained link copies and port bijections as applicable; failure at one hit per pentagon does not."
  },
  {
    "idea": "Merge the rooted-arm proposals into one odd-cycle hub test. On a triangle hub, mix triangle-rooted arms from the sharp 22-join and 16-rim, opened-edge hosts capped by a triangle rab, and the sharp cap with root w joined to 1,8 and a two-port chain between 3,9. Start with two 22-join arms made by deleting 11 and adding 5–10 (root 4), and one rim arm made by deleting 15 and adding 7–14 (root 0). On a pentagon hub use the three-pentagon arms with link multiplicities 2,2,3 and root at the unused port.",
    "why": "The triangle roots suppress to parallel edges, outside the simple-base bridge census. Omit the separate prism-decorated Petersen-cut search: a cut edge lengthens the unique two-edge path between some nonadjacent ends. Relabel those ends 23,24 and take A={23,24}, B={25}. The original residual is bipartite, cut subdivision preserves cycle parity, and no subdivision vertex is B, so the proposed prism extension works.",
    "compute": "Deduplicate attainable capped root-profile tables before mixing arms. For each of the 24 triangle or 80 pentagon hub colourings, at position i require p_i(c)+1+d_hub(i,C_c)>r(c) for each nonempty hub class C_c. Forbid adjacent hub positions from both choosing a B root. These exhaust cross-bridge conflicts.",
    "progress_signal": "Count hub colourings with a simultaneous profile choice. An empty table join identifies an explicit arm tuple for intact-CNF certification; incompatibility with one preferred hub labelling does not."
  },
  {
    "idea": "Twist triangles in the sharp 16-rim and sharp 22-join to defeat sheet-constant colourings. On the rim twist subsets of chords {02,13,46,8–10,11–13,12–14} by nonzero shifts modulo 2,3,5. On the join use (01) on 7–12 and 6–13, (12) on 1→20, arbitrary S3 permutations on 3→16 and 8→19, and identity elsewhere.",
    "why": "A B on a triangle of nonzero voltage conflicts with another lift of itself three steps away. Unlike a girth-five Petersen lift, these graphs need not inherit a base colouring. The join has only 36 permutation pairs to test.",
    "compute": "For the rim, find inclusion-minimal chord subsets whose triangles together meet the B class of every base colouring. Use that restriction only to select twists. Test the resulting lifts and all 36 join lifts with the unrestricted intact CNF, allowing the three join cores to choose independently among all 108 local states.",
    "progress_signal": "Distinguish elimination of every sheet-constant colouring from elimination of every colouring. Only the latter, with explicit shifts or permutations and a checked proof, qualifies."
  },
  {
    "idea": "Batch the remaining rim-preserving Petersen lifts by their five spoke permutations. Include the extra-sheet splice for m=2,3,5; the four-sheet orderings of (id,r,r²,r³,(01)) with r=(0123); and the five-sheet placements of (id,id,id,(01234),(01)(234)) or of the five transpositions (j,j+1 mod 5).",
    "why": "One pentagon solver covers all of these. Prioritize three-sheet splices with a two-edge skeleton cut, then eight- and ten-pentagon skeletons. Primitivity removes an intermediate-cover shortcut but is not itself evidence of uncolourability.",
    "compute": "For the splice use (0 m) on spoke 0 and cyclic shifts of the first m sheets fixing m on spokes 1–4, including a zero and a nonzero shift. Canonicalize lifts and skip instances covered by the cyclic, ring or pentagon searches. Give each rim pentagon all 80 local patterns; filter within and between patterns by every forbidden same-colour pair in the intact lift, including pairs on nonadjacent pentagons.",
    "progress_signal": "Record a compatible pattern string per rim or a checked proof that their full join is empty. Neither a one-hit budget nor a bound on the number of B vertices is admissible."
  },
  {
    "idea": "Join the sharp 16-rim to the sharp 30-vertex pentagon expansion across eight edges. Cut all four odd–odd rim chords and the first-copy links 04,13,15,24 of the expansion. Match the increasing odd rim vertices to permutations of the exposed ends (04,40,13,31,15,51,24,42).",
    "why": "Four disjoint rim triangles and six disjoint pentagons survive every wiring, giving a genuine ten-hit lower bound. The cost is higher: up to 8! wirings, rather than a few fragment seeds.",
    "compute": "Branch on a set T of required packing hits. Assign each hit a Boolean choice of A or B: hits at intact distance ≤2 must differ, and at distance 3 cannot both be B. Prune with a 2-SAT contradiction. If feasible and G−T is bipartite, complete the colouring; otherwise branch on adding each vertex of a residual odd cycle.",
    "progress_signal": "An exhausted tree with recorded odd cycles and contradictory implication paths certifies the specified wiring. Do not stop a branch merely because it needs an eleventh hit."
  },
  {
    "idea": "Scale the four-port test to shared-neighbour networks. On K4,4 send cap ports (1,8,3,9) to core indices in rows 0123/0213/0312/0132 and permute the four ports at each Q. On K4,5 use four pentagons of cyclic steps 1,1,2,2 and five caps with ports ordered (1,3,8,9); attach position j of pentagon i to cap port σ_j(i), fixing σ_j(i)=i+j mod 4 for j<3.",
    "why": "Adjacent ports can now put B vertices in different pieces at distance three. These networks test simultaneous constraints absent from a single sharp join, but cost more than the ring seeds. Try the 576 pentagon-network wirings before the 24⁴ core-network wirings.",
    "compute": "Join jointly attainable port profiles across every seam. Require p(c)+1+q(c)>r(c) and, for every internal edge between ports of either piece, forbid B on both external mates. The seams are a matching, so these checks cover every forbidden path of length at most three.",
    "progress_signal": "Measure jointly surviving core or pentagon assignments, not separate seam compatibilities. For an empty join retain all port permutations and a checked intact-CNF refutation on the 88- or 90-vertex graph."
  }
]
