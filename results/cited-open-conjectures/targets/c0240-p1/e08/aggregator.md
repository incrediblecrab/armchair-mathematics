[
  {
    "idea": "Run the unrestricted ten-point search on homometric twins and nearly periodic blocks. For n=32,48, take D={x:x mod (n/2) lies in A}∪{0,±n/4}, choosing one sign at a time; use A={1,2,3,4} and {1,8,9,17}, respectively. Also test D=({0,2,3,5}×Z/2)∪{(1,0),(4,e)} in Z/17×Z/2 for e=0,1.",
    "why": "These reach both unresolved overlap regimes at the first open size. The twins have identical pair correlations but different triple placements; the Z/34 cases have involution overlap eight and eight noninvolutory six-shifts. The reported evidence favors the bound, but testing each whole block settles more than testing selected trades.",
    "compute": "With B=G∖D, enumerate at most 48·1024 block subsets per instance. Deduplicate holes H, weight each full mask P(H)={t:H⊆D+t} by its multiplicity, and prune at target 1025 using the log's anchor and intersecting-weight bounds. Solve the remaining weighted clique problem exactly; do not identify the two signs merely by their correlations.",
    "progress_signal": "Pairwise-intersecting masks of recomputed total weight at least 1025 certify a counterexample. A certified upper bound of 1024 settles that entire instance, not just a trade."
  },
  {
    "idea": "Compare three translated stars on the two twelve-point blocks D={0,1,3}±{0,4,8,13} in Z/19.",
    "why": "This is a low-cost controlled comparison: at shifts 0,4,8 all three pair overlaps are eight for both signs, but the triple intersection has size five versus six. The search starts with at most 3·4096 holes per sign.",
    "compute": "Deduplicate the holes in those three stars and group by placement masks computed using all 19 shifts. Assign each mask to its first containing star. Branch on the selected masks in the first part; after removing their conflicts, optimize the other two parts by weighted bipartite minimum vertex cover. Repeat on inequivalent shift triples if needed.",
    "progress_signal": "Compatible masks of weight at least 4097 certify a gain. A bound of 4096 for one triple excludes only families in that three-star pool."
  },
  {
    "idea": "Test opposite Fano lines with a movable full row. In Z/7×Z/3 take L={0,1,3} and D=(Z/7×{0})∪(L×{1})∪(−L×{2}).",
    "why": "If every pair can use the same choice of full row, the six-point projection bound gives at most 2^7·2^6=8192 holes. The unrestricted test targets exactly what that argument misses: different pairs can choose different full rows.",
    "compute": "Enumerate the subsets of the 21 blocks. For each distinct hole H and full-row choice j, record the seven-bit mask M_j(H)={s:H_(j+1)⊆L+s and H_(j+2)⊆−L+s}, with row indices modulo three. Weight identical triples once per distinct hole. Two triples are compatible iff their masks intersect at some matching j.",
    "progress_signal": "A clique of weight 8193 suffices; its mask triples and exact multiplicities certify the family. An exact optimum of 8192 settles this block without a symmetry assumption."
  },
  {
    "idea": "Screen parity-coset constructions with small quotient graphs. In Z/21×Z/2 take W={0,1,7,14}×Z/2, D=W∪{(8,0),(3,1)}, and U the subsets of W even on a nonempty J⊆W. In Z/31 take D to be four distinct orbits of multiplication by 5, initially those of 1,2,3,4, and U the subsets even on each orbit.",
    "why": "Only nine cosets of size 128 or seventeen of size 256 are needed, respectively. There are at most 336 or 496 admissible cosets before clique pruning. Different words of a difference coset may fit different translates.",
    "compute": "Form A=⋃_t 2^(D+t). Retain XOR cosets wholly contained in A; fix U as one chosen coset and join two candidates iff their XOR coset is wholly in A. On a hit, expand the cosets and down-compress coordinatewise, moving a word only when its lower twin is absent. This preserves admissible differences and size; in the resulting downset H∪K=H XOR (K∖H).",
    "progress_signal": "Verify every pairwise union of maximal compressed holes, including self-pairs, against the actual blocks. The certified sizes would be 1152 versus 1024 or 4352 versus 4096; failure excludes only the chosen coset construction."
  },
  {
    "idea": "Trade a punctured Fano tie against a full star. In Z/7×Z/4 start with D₀=(Z/7×{0,2})∪({0,1,3}×{1}); move (0,2) to a point outside D₀. Choose shifts t_i=(i,e_i), e_i∈{0,2}, independently.",
    "why": "Before perturbation, equal heights give exactly 2^14·8=2^17 compatible holes. This starts from a genuine nonstar tie, and the trade can use any of the 28 shifts to rescue cross-pairs.",
    "compute": "For each Fano line Q=j−{0,1,3}, take all subsets of ⋂_{i∈Q}(D+t_i); their union R is internally compatible because the lines meet. For each star A=2^(D+s), join R∖A to A by disjoint full placement masks. Group identical masks and use their multiplicities as capacities in a bipartite flow.",
    "progress_signal": "Extract a Hall-deficient outside set X and recompute its entire conflict neighborhood N(X). The explicit family X∪(A∖N(X)) has 131072+|X|−|N(X)| holes; only positive deficiency counts."
  },
  {
    "idea": "Use local height majorities to perturb a Fano tie in Z/7×Z/9. Set C=Z/7×{0,1,3}, L={0,1,3}, and D_b=((C∪(L×{2}))∖{(0,0)})∪{(b,4)} for b∈Z/7.",
    "why": "Before the move, arbitrary holes in C with at most one extra point in row 2 give exactly 2^24 holes. Local rules let two holes agree on a shift without requiring every pair to use a predetermined height. Skip any instance already carrying an upper certificate.",
    "compute": "Use the 21 shifts (i,j) with j∈{0,1,3}. Compute exact restricted-mask weights from block intersections by descending superset subtraction. At each i choose one rule: either require a specified height, or require at least two of the three. Aggregate by the resulting active-index masks and maximize the weight of a pairwise-intersecting collection. Two holes active at the same index share an actual shift under either rule.",
    "progress_signal": "Report b, the seven rule choices, the selected masks, and a replayable integer weight of at least 16777217. Recovering the unperturbed tie is a control, not a witness."
  },
  {
    "idea": "Search backward from a family already large enough. In Z/36 choose disjoint seven-sets C,Y and a nine-edge graph E on Y. Require every set to contain C and omit from Y either nothing, one vertex, or the endpoints of one edge; seek a ten-point B.",
    "why": "The family has exactly 17·2^22 members against a star of 16·2^22. Unlike a clique search, this needs no optimization certificate: the only unknown is whether one shape witnesses every pair.",
    "compute": "Enumerate graphs up to isomorphism. Nine edges force a disjoint edge pair e,f; normalize B=C∪(Y∖(e∪f)). Reject an embedding as soon as another disjoint edge pair fails to give a translate of B. For surviving embeddings check every pair of maximal omission patterns, including isolated singletons and self-pairs, with all coordinates outside C∪Y absent.",
    "progress_signal": "C, the seven labeled vertices, the edges and one valid shift per maximal pair are a compact exact certificate. Passing only the disjoint-edge filter is insufficient."
  },
  {
    "idea": "Interleave homometric nine-point layers, but first test whether their combined one-layer system already rules out a gain. In Z/32 let L={0,1,3,4,5,7,12,13,15}, R₀={0,1,3,8,9,11,12,13,15}; in Z/64 take D=2L∪(2R+1), R=R₀+δ.",
    "why": "The separate nine-point bounds do not cover a pair that can choose translation parity. There is nevertheless a cheap shared stopping test: each layer projection must be compatible in the system containing all translates of both L and R₀. If its optimum is 512, every interleaved family has at most 512² members, for every δ.",
    "compute": "Solve that one-layer weighted mask problem first. Only if its optimum exceeds 512, test inequivalent δ. Write P_X(U)={s:U⊆X+s}. For hole 2U∪(2V+1), the even and odd placement masks are P_L(U)∩P_R(V) and (P_R(U)−1)∩P_L(V). Group layer types before multiplying their multiplicities, then optimize using intersection in either matching parity.",
    "progress_signal": "A one-layer gain merely opens the second test. A counterexample requires a specific δ and compatible two-layer types of verified total weight at least 262145."
  }
]
