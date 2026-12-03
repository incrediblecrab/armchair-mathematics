[
  {
    "idea": "Search (k,n)=(4,15) by testing heavy arcs before choosing the diagonal. Start with profile (7,8,4,12), then widen to the other two surviving profiles.",
    "why": "This is the smallest unresolved order and has only three profiles up to reversal. One bipartite matching test can reject a completed matrix for every possible diagonal. The reported exclusions through order 14 are consistent with the degree conclusion; they are not a proof at order 15.",
    "compute": "Start with seven degree-5 and eight degree-6 rows; use eight degree-5 columns, six degree-6 columns and one degree-7 column. Plant a four-edge low–low matching and three five-vertex high–high trees with part sizes (3,2),(3,2),(2,3). For each heavy cell rc, remove the rows adjacent to c and columns adjacent to r. Require matching number at most 8 in a 9×9 residual, or 7 in an 8×9 residual. By König's theorem this is exactly the condition for ten independent residual vertices; restoring r,c gives a sole-entry rectangle of total size 12. Contract a mixed-only perfect matching. For wider coverage enumerate the remaining packed forests and admissible margins, using the same ten-independent-vertex test.",
    "progress_signal": "Count forest types admitting all heavy rectangles jointly. A hit needs labeled adjacency, degrees, reachability after all 576 allowed deletions, and a sole-crossing cut for every heavy arc. Failure of the three-tree template alone does not exclude its profile."
  },
  {
    "idea": "Search (3,15) with one high–high diagonal, merging the cycle-opening and tree-joining proposals.",
    "why": "The log excludes one placement of (7,7,2,13), not that profile. Opening a six-cycle puts the two copies of the remainder vertex at opposite ends of the same path. A second tier tests (7,7,3,14) with the same exact matching calculation.",
    "compute": "Use eight degree-5 and seven degree-4 vertices per matrix side. First plant a high–high six-cycle and two trees on the remaining ten endpoints, starting with oppositely colored five-vertex paths; use two disjoint low–low edges. Next try an eight-cycle plus an eight-vertex path, or two eight-vertex trees joined by the proposed diagonal, with three low–low edges of cover number at least two. For every high–high cell rc remove the neighbors of c and r. A perfect matching in the residual 10×10 graph forces rc onto the diagonal; otherwise eleven independent residual vertices give its sole-entry rectangle. Require a perfect diagonal with exactly one high–high cell, containing every forced cell, and no low–low cell.",
    "progress_signal": "A matrix survives only if one diagonal resolves all heavy cells simultaneously. Contract it, check all 121 allowed deletions, and retain the two omitted vertices and shores for every off-diagonal heavy cell. For unrestricted coverage, continue through the log's other forests and profiles rather than counting these templates as exhaustive."
  },
  {
    "idea": "At (3,15), glue two six-vertex interiors along three shared terminals and plant staggered cuts.",
    "why": "This tests the smallest unresolved order without requiring an intact seed splice. Each planted deletion leaves only one shared terminal, so a simple bypass cannot leave a bag and return through a different terminal.",
    "compute": "Forbid private-to-private arcs between bags. In the fixed-interior tier use private out-neighbors 1:{4,5}, 2:{3,5,7}, 3:{1,4}, 4:{3}, 5:{2,7}, 7:{1,2,5} in one bag and reverse them in the other. After deleting distinct terminal pairs, require 1→5 to be the sole entrance to {2,5,7} in the first bag and 5→1 its sole exit in the second. In a separate free-interior tier use private triples P_i,Q_i, terminals a in P, b in Q and z high both ways; plant a sole entrance into P_1 after deleting {a,z} and a sole exit from Q_2 after deleting {b,z}. Solve the remaining degrees, connectivity cuts and heavy witnesses jointly.",
    "progress_signal": "Look for a completion in which every heavy arc, not just the two planted arcs, has a separator. Verify the labeled graph on all 121 deletions; UNSAT excludes only the specified tier."
  },
  {
    "idea": "Exhaust the 15,660 two-twist, matching-repaired lifts of the nine-vertex seed at (3,18).",
    "why": "This is the cheapest fully specified family. The lift has only two exits per sheet before repair, so the added matching is not automatically dispensable.",
    "compute": "Use outgoing masks (164,305,168,338,329,196,148,38,11). Twist exactly two of the 30 arcs between sheets. Add a perfect matching between the copies of {0,6,8}, orienting it with both cross-sheet directions represented. Enumerate C(30,2)·6·6 assignments, reject duplicate arcs or invalid degrees, and check all 172 allowed deletions. For each heavy u→v find a pair S avoiding u,v such that u cannot reach v in (D−uv)−S.",
    "progress_signal": "Report surviving assignments after simplicity, connectivity and all-heavy criticality separately. The twists, oriented matching, and reachable shore for each heavy witness reconstruct a positive certificate."
  },
  {
    "idea": "Exhaust the directed-triangle family at (3,18), rather than orienting a matching in an already robust bidirected line graph.",
    "why": "There are only 101,760 labeled cases. The bidirected core consists of six disconnected triangles, so the log's simultaneous-dispensability exclusion does not apply.",
    "compute": "Use vertices (i,j) modulo six with j in {i−1,i,i+1}. Bidirect each column triangle. Orient each row triangle transitively with source s_i in an even column and sink t_i in an odd column. Add t_i→s_π(i) for a derangement π, and match the three even-column middles to the three odd-column middles, directed even to odd. Enumerate 64·265·6 choices. Test connectivity under all 172 deletions and seek a sole-crossing cut for each of the 15 heavy arcs.",
    "progress_signal": "The row orders and two permutations reconstruct the graph. Retain them only with all 15 witnesses; connectivity alone does not test minimality."
  },
  {
    "idea": "Search bidirected-cycle cores with permutation chords and an oriented matching, using interval cuts before general reachability tests.",
    "why": "For a chord, the witness search is exact and small: deleting two nonadjacent cycle vertices leaves exactly two bidirected paths. This makes joint chord selection cheaper than unrestricted cut enumeration.",
    "compute": "At (3,16), add a permutation avoiding loops and cycle neighbors, with at least one cycle longer than two, then an oriented perfect matching of absent arcs. At (3,18), use the restricted permutation i→i±2 modulo six inside each consecutive six-vertex block, one sign per block, and match nonedges across blocks. Require crossings both ways for every nonadjacent deletion pair. Each heavy chord must be the sole crossing of an oriented interval cut: there are 208 at order 16 and 270 at order 18. Test heavy cycle arcs separately by deleting the arc and seeking an endpoint separator.",
    "progress_signal": "A surviving assignment must protect every matching arc as well as every other heavy arc. Save the permutation, oriented matching, degrees and cuts, and replay connectivity on the reconstructed graph."
  },
  {
    "idea": "At (5,20), search a noncyclic heavy forest with shared-neighbor leaves and free mixed blocks.",
    "why": "The excluded cyclic matrices failed because every heavy residual had a perfect matching. This construction imposes the opposite condition on all 15 residuals at once, without reusing the excluded cyclic pattern.",
    "compute": "Use ten degree-6 and ten degree-7 vertices on each matrix side. Plant a high–high six-vertex path, two three-leaf stars centered on opposite sides, and two three-vertex paths centered on opposite sides. Plant a five-edge low–low matching. For each heavy cell require matching number at most 12 in its 13×13 residual: fourteen independent residual vertices give a sole-entry rectangle of total size 16. Require a mixed-only perfect diagonal and |N(U)|≥|U|+5 for every row set of size 1 through 15.",
    "progress_signal": "One matrix must satisfy all 15 deficiencies and expansion simultaneously. Contract the diagonal, retain the four-vertex separators and check all 6,196 allowed deletions."
  },
  {
    "idea": "At (3,20), search two separate light-arc templates with exact heavy-forest and residual-degree constraints.",
    "why": "Both templates make every nonheavy arc critical by degree. The four-bag version reduces completion to four small internal matrices; the light-star version instead supplies resources for two small witness shores.",
    "compute": "Give ten P vertices degree pair (out,in)=(3,4) and ten Q vertices (4,3). In the four-bag tier split each type into two bags of five. Send light channels 0 and 1 to their counterparts in the corresponding bag, and channel 2 to its counterpart in the opposite bag. Allow only within-bag internal arcs and a 16-edge Q→P forest with degree sum eight per bag. In the separate star tier fix the light arcs p0→{q1,q2,q3}, {p1,p2,p3}→q0 and p4→q4. Plant q1→p6 as sole exit from {q1,q2,p0} after deleting {q3,q5}, and q6→p1 as sole entrance into {p1,p2,q0} after deleting {p3,p5}; make them heavy leaves at q1 and p1 respectively. Complete a 17-edge heavy forest. In both tiers reject incompatible residual degrees by bipartite flow.",
    "progress_signal": "Require 16 or 17 simultaneous heavy witnesses, respectively, and reachability after all 211 deletions. Record which tier was searched; the two light patterns are alternatives, not joint constraints."
  },
  {
    "idea": "At (3,24), repair a four-bag cubic line graph with four arcs that have gate-cut witnesses by construction.",
    "why": "Unlike the excluded line-graph family, the host without repairs has known two-vertex cuts. The repairs address those cuts without requiring every optional line-graph edge to remain bidirected.",
    "compute": "Join four copies of K4 minus a_i b_i cyclically by b_i a_(i+1), then take the line graph. Let B_i be its five private edge-vertices and g_i its outgoing link vertex. Choose distinct t_i,h_i in B_i and add t_i→h_(i+2). Allow either, both or neither direction on each line-graph edge. Require (out,in)=(4,3) at t_i, (3,4) at h_i, and either pair elsewhere. Deleting g_(i−1),g_i makes the repair the sole exit from B_i. Solve for a sole-crossing cut for every other selected heavy arc.",
    "progress_signal": "The useful milestone is protecting all internal heavy arcs while retaining the four gate witnesses. Verify the resulting adjacency on all 301 allowed deletions."
  },
  {
    "idea": "Treat the switched (4,28) two-lifts as one staged search, not separate proposals for each switch.",
    "why": "A one-sheet switch preserves degrees but can destroy a known bypass without destroying its sheet-mate. Start with bounded sign sets; unrestricted signs and eight-switch repairs are substantially more expensive.",
    "compute": "Use base masks (356,712,1283,534,108,89,51,12803,9733,3210,6420,13352,10448,6560), lifting u→v by sheet XOR b_uv. First vary the 13 heavy signs and the seven signs on 2→1, 7→9, 7→12, 6→1, 7→13, 5→3, 3→1; swap the sheet-zero heads on 0→2 and 5→4. This costs 2^20 assignments before pruning. Broader tiers can vary the switch and signs, including heavy/light switches that reduce the heavy count. Reject four internally disjoint bypasses only when they survive in the actual switched graph. Test each remaining heavy copy separately for an endpoint separator of size at most three.",
    "progress_signal": "Require the bits, switches, final adjacency and a cut for every surviving heavy copy, followed by all 3,683 connectivity checks. Breaking a recorded base bypass is a pruning milestone, not a counterexample."
  }
]
