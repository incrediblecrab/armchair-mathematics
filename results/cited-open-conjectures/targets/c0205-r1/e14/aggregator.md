[
  {
    "idea": "Search the remaining mixed-cut interfaces at (k,n,h)=(3,15,12), starting with the four-edge matching on seven X and eight Y vertices.",
    "why": "A mixed witness is necessary. If all witnesses were pure, every R would contain at least three X and every L at least three Y: a pure side of size one or two cannot sustain semidegree four on its high-degree side with one crossing arc. A pure L leaves at most two X outside R, so disjointness makes its tail a leaf; dually, a pure R makes its head a leaf. The heavy forest would therefore consist of three stars, each with at most floor(max(x,y)/3) edges, fewer than twelve in total. This also disposes of both t=3 profiles. For the specified repeated-tail interface, this argument rules out pure-only completions independently of the logged mixed-cut refutation.",
    "compute": "First try the cheap subfamily obtained from the logged (4,15) attainer: permute its four matched heads in all 24 ways and delete one internal cycle cover per class. Then enumerate the remaining four-arc interface types up to class-preserving relabeling, without restricting interiors to the seed. Plant one mixed sole-crossing cut up to symmetry and require a two-vertex sole-crossing cut for every other heavy arc in the same adjacency.",
    "progress_signal": "A positive result is 15 successor masks passing all 121 deletion checks, with twelve two-vertex separators. Failure of the cycle-cover subfamily alone does not close the four-matching case."
  },
  {
    "idea": "Exhaust the (4,16,12) layer by joining pure-side witness masks on four alternating paths.",
    "why": "This covers the whole layer, not just interval or seed-derived graphs. The four-edge interface matching forces pure witnesses. Each R contains at least three X: if L is pure it contains at least five X on the opposite side R, and if R is pure its indegree-five requirement rules out size one or two. Disjoint R fragments at a common tail therefore bound its heavy degree by two; reversal bounds head degrees by two. Sixteen heavy copies and twelve forest edges leave exactly four paths, counting isolates.",
    "compute": "Enumerate colored path orders and matched endpoint sets. For each feasible Y interior, test its 255 nonempty subsets U and mark y→x when |N⁺(U)|=4 and y→x uniquely reaches x from U. Compute dual marks for X interiors. Join actual interiors whose masks cover all twelve arcs, then test the 24 interface bijections. The seed-augmentation and interval proposals need not be separate searches.",
    "progress_signal": "A covering join supplies twelve explicit three-vertex separators by removing the marked endpoint from each boundary. A counterexample additionally requires all 697 deletion checks to pass; exhausting the joins without a passer closes the layer."
  },
  {
    "idea": "Exhaust the (3,15,13) one-gateway profile with x=y=7 and t=2, postponing the choice of contraction matching.",
    "why": "The pure-side rule gives a further reduction: every R contains at least three of the eight X-or-gateway vertices, and every L at least three of the eight Y-or-gateway vertices. Disjointness bounds every heavy degree by two. Thus the thirteen heavy edges on sixteen tail/head copies form three paths, including isolates. There is no need to guess balanced gateway spokes, prescribe a square or hexagon, or require a minimal seed before adding the gateway.",
    "compute": "Enumerate the three colored paths and distinguish nonadjacent gateway tail and head copies. In a 15-by-15 incidence matrix, add their matched diagonal to the thirteen high–high edges, prescribe two independent low–low edges, and fill the opposite-degree blocks to degrees four and five. Require a perfect matching using the gateway diagonal and otherwise opposite degrees. Test |N(U)|≥|U|+3 for every row set of size 1 through 12. For each heavy edge rc require a tight U in which r is the unique neighbor of c. All tests use one matrix and are independent of which admissible matching is chosen.",
    "progress_signal": "After contraction, if v is the row matched to c, the matched preimages of N(U) outside U∪{v} are the two separator vertices. Retain the matching, rows, thirteen separators and all 121 connectivity checks."
  },
  {
    "idea": "Try the seven-by-eight two-block fork at (3,15), without identifying the blocks with degree classes.",
    "why": "This plants seven critical arcs before either interior is chosen. It is cheaper than an unrestricted adjacency search and differs from the excluded repeated-tail degree-class interface.",
    "compute": "Use only aᵢ→bᵢ for i=0,1,2 in one direction, and b₃→a₃,a₄; b₄→a₅; b₅→a₆ in reverse. Give b₃ one internal outgoing arc. Search the 98 loopless interior bits, requiring minimum semidegree three and no (3,3) vertex; start at twelve heavy arcs. The forward arcs are witnessed by deleting the other two forward tails, the reverse singleton arcs by deleting b₃ and the other singleton tail, and the fork arms by degree. Test connectivity and internal heavy-arc deletions on the quotient of the surviving interior strongly connected components.",
    "progress_signal": "One completion must pass all 121 deletion checks and yield a failing deletion for every internal heavy arc. Closing this block pattern would not close the corresponding degree profile."
  },
  {
    "idea": "Search small one-defect seeds whose sole (3,3) vertex can be removed by a two-copy splice.",
    "why": "A search on nine or eleven vertices can produce a candidate on sixteen or twenty. The decisive seed condition is not just minimality: every heavy arc needs a separator avoiding the root, so a detour through the second copy cannot repair it.",
    "compute": "Use one root p of degree (3,3), m vertices of degree (out,in)=(3,4), and m of degree (4,3), first m=4 then 5. Reject immediately if a heavy u→v has the bypass u→p→v. Require strong 3-connectivity and a root-avoiding two-separator for every heavy arc. Delete p in two copies and match the three former predecessors in each to the three former successors in the other. Any external detour projects to a walk through p; each new matching arc is critical by deleting the other two tails.",
    "progress_signal": "A passing seed gives reconstructible doubled rows and inherited separators. Verify all 137 or 211 deletion sets in the doubled graph before reporting it."
  },
  {
    "idea": "Rematch the nine-vertex cyclic block after choosing its three incoming and three outgoing ports.",
    "why": "This is a bounded order-27 search in which most rejection can happen on nine rows. Choosing the matching last permits a removable incidence to become a discarded diagonal rather than a removable digraph arc.",
    "compute": "Use seed masks [394,457,56,387,97,22,52,84,100], add the diagonal to its incidence matrix B, and remove zero, one or two incidences. For port triples O,I require |N_B(U)|−|U|+|U∩O|≥3 for every nonempty row set and the transposed condition with I for column sets. For this local-witness construction, force every incidence whose deletion preserves both tests into the perfect matching. Forbid pairs with both port-adjusted degrees four. Contract, link three copies cyclically by port bijections, and test the resulting graph directly.",
    "progress_signal": "An admissible matching supplies local cut witnesses for unmatched internal arcs. Retain 27 rows only if all 379 deletion sets pass and every heavy arc has a verified separator."
  },
  {
    "idea": "Switch heavy and interface arcs in the three-copy order-21 core, rather than retrying gateway placements.",
    "why": "The unswitched construction violates the heavy-forest condition. Each switch removes one heavy edge and one interface edge while preserving every degree, so forest and matching tests can prune before connectivity testing. This is a more expensive, restricted family.",
    "compute": "Use core masks [10,73,56,3,97,22,52] in three copies. Match {0,1,3} to {2,4,6} in the next copy and independently to {2,5,6} in the previous copy. Across the 6^6 port choices, make three through six disjoint trades replacing X→Y and Y→X arcs by previously absent loopless X→X and Y→Y arcs with the same margins. Keep only heavy forests and interfaces of matching number at least three.",
    "progress_signal": "For one switched adjacency require all 232 deletion checks and a two-separator for each of its 15 through 18 remaining heavy arcs. A forest alone is not evidence of minimality."
  }
]
