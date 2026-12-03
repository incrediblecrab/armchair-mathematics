[
  {
    "idea": "Search the balanced k=3, n=12 frontier first where the heavy forest H has a perfect matching. Fix that matching as M={y_i→x_i}; test (|F|,|H|)=(4,10) and (5,11).",
    "why": "A forest's perfect matching is unique. Contracting M leaves an oriented forest on six indices, and deleting M leaves a directed 3-regular core C. This gives a small outer enumeration without restricting C to the excluded bidirected bases.",
    "compute": "Enumerate the 17,280 labeled four-edge or 41,472 five-edge oriented forests up to relabeling. Choose F⊆X→Y of the same size with matching number at least three, then fill the loopless internal blocks to make C 3-regular. For each |S|≤2, record the surviving M-exits of every nonempty proper union of SCCs with no exit in C−S. No record may be empty, and each m∈M needs a singleton record. Test the other heavy arcs on that same C+M. A cheap first tranche is C equal to a bidirected 12-cycle plus a non-involutive permutation: only the 54 nonadjacent deletion pairs disconnect the underlying cycle.",
    "progress_signal": "Exhaustion settles the matched-forest tranche of each pair. Here and below, accept a hit only with a rebuildable arc list, every degree pair and none (k,k), forward and reverse reachability after every |S|<k, and an endpoint-avoiding S for every uv with v unreachable from u in (D−uv)−S. No such hit is reported."
  },
  {
    "idea": "Finish the two zero-excess order-12 pairs by constructing unmatched heavy forests from the cuts they must hit.",
    "why": "This covers the complement of the first search. It enforces all private cuts on one completion, precisely where individually feasible witnesses failed at (3,9).",
    "compute": "Fix the light graph L=P∪F∪Q, with X outdegrees and Y indegrees three and F of matching number at least three. For every two-vertex S and nonempty proper shore A with no exit in L−S, store the mask (Y∩A)×(X∖(A∪S)) with its cut. Reject empty masks and discard strict supersets. Enumerate inclusion-minimal hitting sets H with row sums 4−d_Q⁺(y), column sums 4−d_P⁻(x), no cycle and no perfect matching. An equivalent host encoding is available: some perfect X→Y matching misses F, since |F|≤5 and K₆,₆ splits into six perfect matchings. Adding it gives a 4-regular host; its deletion must leave every cut crossed and a private cut for each heavy arc.",
    "progress_signal": "A private mask supplies a stored separator for its unique heavy arc; a light arc uses the other two neighbors on its degree-three side. Replay all 79 vertex deletions for a hit. Exhaustion together with the first search settles both pairs, not just a choice of regular core."
  },
  {
    "idea": "Extend the light-cut search to the remaining balanced order-12 pairs (3,10), (4,11) and (3,11), in (|F|,|H|) notation.",
    "why": "The excess above degree four on each high side is only one, one and two, respectively. In (3,10) the unique surplus tail u and head v cannot be adjacent: deleting u→v would preserve private cuts for all nine remaining heavy arcs, contrary to the reported (3,9) exclusion even without strength.",
    "compute": "Distribute δ=|H|−|F|−6 excess units independently among Y tails and X heads. Use the preceding hitting-set test with high-degree targets 4 plus those assigned excesses. For a cheap (3,10) tranche, replace a→b in a balanced (3,9) skeleton by absent arcs u→b and a→v, leaving u→v absent. Relative to the skeleton without a→b, the new arcs must cover every empty cut, each must privately cover one, and neither may spoil every private cut of a retained heavy arc.",
    "progress_signal": "Report exhaustion by surplus profile. Failure of the replacement tranche alone does not exclude (3,10); exhaustion of the unrestricted margin search does."
  },
  {
    "idea": "Repair the k=3 order-14 interval seed outside the interval family, first by switches and then by unrestricted mixed-block filling.",
    "why": "The seed has two disjoint heavy four-cycles. Breaking both removes a proven forest obstruction; rebuilding mixed blocks can destroy bypasses that survived the interval enumeration.",
    "compute": "Use the logged seed doubling starts 0,4, omitting 1,6, with length-five starts 0,4,5,7,8,9,13. Enumerate distinct matrices after two through five switches exchanging occupied 5-to-5 and 4-to-4 cells for vacant mixed cells. Keep the seed diagonal; reject cyclic heavy blocks or low-to-low matching number below three. For the broader two-deletion search, remove one heavy cell from each square (starts 0,13 against columns 0,3; starts 8,9 against columns 11,12) and two of eight low-to-low cells: 448 block pairs before symmetry. Refill both mixed blocks to the original margins and require a mixed perfect diagonal. On the same filling require |N(U)|≥min(14,|U|+3) for every nonempty row set, with the test failing after each individual heavy-cell deletion.",
    "progress_signal": "Count block pairs admitting one expanding filling with all 13 tree cells critical, not the number of cells individually witnessable across fillings. Contract the diagonal and replay all 106 deletion sets for any survivor."
  },
  {
    "idea": "Cover the full k=3, n=14 two-hub case by enumerating the augmented high-to-high block, starting with a branching family rather than another prescribed path.",
    "why": "The sieve forces x=y=6, one X→Y bridge and 15 heavy arcs. The heavy graph is a spanning tree on 8+8 copies; restoring the two hub diagonals gives a connected 17-edge bipartite graph K. This covers the untested placements as well as branching trees.",
    "compute": "Start with K consisting of three paths of lengths 3,5,9 sharing their endpoints; there are 31 pairs of internal marks on different paths. Then enumerate the remaining K up to isomorphism, skipping the excluded marked placements. Add six low rows and columns, one low-to-low cell, and mixed blocks giving augmented degrees four at low copies and five at high copies. Require expansion for k=3. Two disjoint K-edges must contain every individually removable K-edge, leave a tree when deleted, and extend to a perfect diagonal using only mixed cells. The marks themselves need not be removable.",
    "progress_signal": "Track exhaustion by K and mark orbit. A surviving diagonal determines both hubs and the whole digraph; verify its 106 deletion sets and all 50 arc witnesses."
  },
  {
    "idea": "At k=4, n=14, preserve the two known private cuts while releasing the converse symmetry and the prescribed heavy forest.",
    "why": "This starts with two compatible witnesses. Unlike the 490 excluded cases, the X and Y internal blocks are independent, and the remaining heavy arcs can change.",
    "compute": "Use (out,in)=(4,5) on seven X vertices and (5,4) on seven Y vertices. After deleting {x₂,x₅,y₅}, force y₂→x₃ to be the sole entrance to {x₃,x₄,x₆}; force the reversed, X/Y-exchanged cut for y₃→x₂. Start with F={x_i→y_i:0≤i<4} and any 11-edge heavy forest. Solve degrees, strength and a private cut for every other heavy arc jointly. Then allow other F placements and sizes five or six, with |H|=7+|F|. A broader pass keeps the two separators but lets their shores vary.",
    "progress_signal": "Measure how many heavy arcs have private cuts simultaneously outside the excluded symmetric family. Only a completion witnessing all of them and passing all 470 vertex deletions qualifies."
  },
  {
    "idea": "Screen four-port splices of two copies of the explicit k=4 seed before enumerating any inter-copy wiring.",
    "why": "A small local bypass test can reject an entire set of wirings at once. All eight new arcs already have witnesses: delete the other three exit tails in their source copy.",
    "compute": "Use X row masks (38,37,88,112,78,89,27), the transpose on Y, x_i→y_i for i<4, y₀→x₀, and both heavy orientations on index edges 01,12,23,45,56. Remove a four-edge heavy matching per copy. Reject a matching if any retained heavy arc has four internally vertex-disjoint bypasses inside its punctured copy. Pair surviving freed tails to the opposite freed heads by independent bijections. The equal-matching, corresponding-port twist is a subcase, not a separate search.",
    "progress_signal": "Count surviving puncture types before paying for up to (4!)² wirings per pair. Require witnesses for all 14 retained heavy arcs on the final wiring and replay all 3,683 vertex deletions; old seed witnesses cannot be assumed to survive."
  },
  {
    "idea": "Test previously unexamined independent signings of the specified eight-vertex base as k=3 two-sheet lifts.",
    "why": "The seven heavy base edges form a spanning path, so sheet relabeling fixes their signs to zero. This leaves an exact budget of 2²¹ signings before further symmetry reduction.",
    "compute": "On x₀,…,x₃ take all loopless arcs except x_i→x_{i+1} for i<3; use the transpose on Y. Add x_i→y_i for i<3 and y_i→x_j for ij in {01,11,12,22,23,33,30}. Lift each arc u→v to (u,b)→(v,b XOR s_uv), skipping previously tested isomorphism classes. For each heavy base arc test one lift for an endpoint separator of size at most two after arc removal; sheet exchange supplies its mate.",
    "progress_signal": "A single signing must clear all seven representative tests and all 137 vertex deletions. Exhaustion excludes this signed base only, not two-sheet lifts generally."
  },
  {
    "idea": "Search a four-lobe k=3 construction using exact eight-vertex boundary tests instead of enumerating 35-vertex digraphs.",
    "why": "Four identical lobes attached to three gates give every gate degree (4,4) and certify all 24 attachments. An untouched strongly connected lobe links the surviving gates, so internal criticality can be tested locally.",
    "compute": "Choose a strongly connected loopless lobe L, distinct entries a=(0,1,2), and distinct exits b₁,b₂,b₃. In each copy add only z_i→a_i and b_i→z_i. For all 255 nonempty U⊆V(L), require |N⁻_L(U)|+#{i:a_i∈U}≥3 and |N⁺_L(U)|+#{i:b_i∈U}≥3. Reject augmented degree (3,3). For every internal e, some bound must fall below three in L−e; its counted neighbors and gates give the separator. For each attachment delete the other two gates.",
    "progress_signal": "One lobe and exit triple passing every local test determines the full object. Replay all 631 vertex deletions and the per-arc witnesses on its four-copy expansion."
  }
]
