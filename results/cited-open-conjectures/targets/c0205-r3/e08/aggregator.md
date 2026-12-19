[
  {
    "idea": "Search the order-14 k=3 family in which exchanging A_i and B_i reverses all arcs.",
    "why": "This reaches the first order not covered by the reported exclusions with one 7-by-7 matrix and only five independent heavy-arc witnesses. The evidence through order 13 favors a (3,3) vertex at small orders; it does not settle k=3 or challenge the k=2 theorem.",
    "compute": "Choose a five-edge forest F on seven indices, a three-element set Q, and an involution π on Q. For ij in F put B_i→A_j and B_j→A_i; for i in Q put A_i→B_π(i). Use a loopless matrix M inside A and its transpose inside B. Enumerate M with row sums 3−1[i∈Q] and column sums 4−deg_F(i), up to simultaneous index relabeling. Check all 106 vertex deletions of size at most two. Delete one heavy arc per forest edge and seek a separator blocking its tail from its head; reversal certifies its mate.",
    "progress_signal": "Five simultaneously witnessed representatives suffice. Here and below, a hit must include the final adjacency rows, degree pairs, forward and reverse spanning trees after each allowed deletion, and a sole-crossing cut for every arc. Light-arc cuts can be generated directly from the degree-three or degree-four endpoint, as appropriate for k."
  },
  {
    "idea": "Search the order-14 k=3 involution with one fixed vertex in each of two seven-vertex degree classes.",
    "why": "This preserves arc direction rather than reversing it. The fixed vertices permit an odd three-arc A→B matching, which a fixed-point-free cover cannot realize. Orbit variables reduce the search without assuming any vertices are twins.",
    "compute": "Give A degree pairs (out,in)=(3,4) and B pairs (4,3). In each class fix vertex 0 and exchange the members of three pairs. Prescribe A0→B0 and the parallel matching from the first A pair to the first B pair. Enumerate the other loopless arc orbits subject to the degrees. The ten B→A arcs must form a forest with four components, counting isolates. Check the 106 deletion sets and test criticality by removing one arc, not its whole orbit.",
    "progress_signal": "Report strong completions by the number of simultaneously critical heavy orbits. Five are required: B0→A0 is forbidden by parity, so all ten heavy arcs occur in pairs."
  },
  {
    "idea": "Search order-14 k=3 digraphs with a three-vertex separator and private sides of sizes five and six.",
    "why": "This tests asymmetric digraphs at the next order. The small shared boundary allows exact reuse of partial computations without adding a terminal clique that could destroy a criticality witness.",
    "compute": "Allow no arcs between private sides; assign terminal-to-terminal arcs to one bag only. Require seven vertices of each type (3,4) and (4,3), a three-arc A→B matching, and a ten-edge heavy forest. For every deletion set S of size at most two, tabulate each bag's reachability on surviving terminals and whether every surviving private vertex both reaches and is reached from a terminal. The union is strong exactly when both private tests pass and the union of terminal relations is strong. After removing a heavy arc, recompute only its bag's table.",
    "progress_signal": "Count compatible bag pairs passing all 106 connectivity tests, then how many of their ten heavy arcs have witnesses in the same union. A failed bag test after arc removal identifies the deletion set for direct certificate extraction."
  },
  {
    "idea": "Run the bounded 16-vertex k=3 path-lift search with one asymmetric head-column swap.",
    "why": "The cost is explicit: 2^20 masks. The swap preserves the degree pairs and heavy forest but breaks sheet symmetry, so the complete exclusion for two-sheet star covers does not cover this family.",
    "compute": "On each four-label class use all internal nonloops except i→(i+1 mod 3) for i<3. Add A_i→B_i for i<3 and orient the path A3–B0–A0–B1–A1–B2–A2–B3 from B to A. Lift each arc with a binary sheet shift, then exchange head columns (A0,0) and (A1,0). Set the seven path signs to zero and the A1→A0 sign to one to avoid a loop. For each remaining mask check all 137 deletion sets and test each of the 14 heavy arcs individually.",
    "progress_signal": "An exact histogram of strong masks by simultaneously critical heavy arcs is useful even without a hit. Fourteen, not seven orbit representatives, are required after the swap."
  },
  {
    "idea": "Split the unique (3,3) root of an 11-vertex k=3 core into three terminals before gluing four copies.",
    "why": "Unlike further greedy thinning of the reported gadget, this eliminates private (3,3) vertices by construction. The 43-vertex candidate can be screened exactly on a single 13-vertex closure.",
    "compute": "Enumerate strongly 3-connected rooted cores with five private vertices of each type (3,4) and (4,3) and exactly two A→B arcs forming a matching. Replace the three root contacts in each direction by p_i→t_i→q_π(i), trying all six relative permutations. Temporarily complete the terminals to a bidirected clique; check all 92 deletion sets and require every private heavy arc to have a sole-crossing witness. Glue two forward and two reversed copies without clique arcs. An undamaged outside copy realizes paths between surviving terminals, and a local cut extends by placing all outside copies on the terminals' shore.",
    "progress_signal": "One passing core and port permutation suffice. Each real terminal contact is witnessed by deleting the other two terminals; the full four-copy graph must contain no temporary clique arc."
  },
  {
    "idea": "Merge the unequal two-block k=3 splice searches, using independent side tests when root closures are strongly 3-connected.",
    "why": "For rooted sides, internal criticality can be decided before pairing the cores or trying the 36 port bijections. The test allows a witness deletion in each half, so the logged exclusion requiring the root to remain on a witness shore does not discard these cases.",
    "compute": "Start with private side orders (9,10) and (10,11). On each side let O be the three former root predecessors and I its three successors. For each internal heavy arc e enumerate local partitions (U,T,W) with e the sole U→W arc. Require |T|+min(|O∩U|,|I∩W|)≤2. The minimum counts the matched far ports to delete when placing the opposite side on W or U. This is exact: at most one outside deletion leaves the opposite interior strong; two outside deletions alone cannot block a bypass in the untouched strongly 2-connected local interior. For the separate unrooted (8,10) variant, use one internal three-arc A→B matching per side and three B→A crossings each way; use the opposite side's actual entry-to-exit reachability after deletion, not the rooted shortcut.",
    "progress_signal": "For rooted sides, count sides on which every internal heavy arc passes, not merely pairs surviving a timeout. For the unrooted variant, all nine internal heavy arcs must pass in one assembled graph. Each crossing arc is witnessed by deleting the other two matching tails in its direction."
  },
  {
    "idea": "Search the order-14 k=3 path-forest matrix family before identifying rows with columns.",
    "why": "This tests a fixed heavy forest without imposing any automorphism or balanced separator on the digraph. Pairing is more expensive than the symmetry searches, but tight row sets give exact constraints rather than a heuristic pairing score.",
    "compute": "Use seven rows and seven columns of each degree, three or four. Put a three-edge matching in the low-to-low block and paths of orders 4,4,3,3 in the high-to-high block, with the two shorter paths centered on opposite sides. Complete the degrees. Pair rows to opposite-degree columns along nonedges by a bijection p. For every row set X with 1≤|X|≤11 require |N(X)∪p(X)|≥|X|+3. For each heavy entry (r,c), require equality for some X containing r, with c outside p(X) and r the only row of X meeting c.",
    "progress_signal": "One pairing must satisfy all ten heavy-entry constraints. Each tight set supplies its own separator: remove p⁻¹(N(X)∪p(X)) minus X and minus the head p⁻¹(c). Do not reject a matrix for deficient expansion before adding p(X)."
  },
  {
    "idea": "For k=4, change the 18-vertex cubic line-graph base before completing its oriented matching.",
    "why": "The earlier matching search left the base arcs intact. Two finite modifications target that obstruction directly and share a cheap rejection test before matching enumeration.",
    "compute": "On the bidirected line graph from graph6 KHaKAD@CH_`o, try the 117 nonadjacent head-column swaps first, then two disjoint such swaps. Alternatively, on the hexagonal prism partition line vertices by edge indices 0–2 versus 3–5, and exchange four original opposite-direction crossing pairs for same-class arcs, preserving degrees and leaving four disjoint A→B arcs. In each modified base C enumerate nine missing matching arcs directed from matching tails to heads. Discard a possible addition x→y if no deletion of at most three other vertices blocks x from y in C: adding further arcs cannot make it critical. Reject cycles in the completed split heavy graph, then check all 988 deletion sets.",
    "progress_signal": "Record bases admitting a perfect matching of individually eligible additions, then require every heavy arc to be critical in one completion. In the four-exchange prism case the target is exactly 13 heavy arcs."
  },
  {
    "idea": "Rewire three copies of the explicit gadget after excising all eight (3,3) labels, searching output graphs rather than port permutations.",
    "why": "This gives a 15-vertex k=3 search with no inherited defect. The degree and forest bounds leave only two heavy-arc counts, a more informative target than increasing the size of the greedy gadget.",
    "compute": "Retain labels (3,11,6,7,12), the bidirected edge 3–11 and the bidirected path 6–7–12 in each copy. Use degree pairs (3,4),(3,5),(4,3),(4,3),(4,3) in two copies and reverse them in the third. First enumerate residual arcs only between distinct copies. For the pooled-port variant, also allow same-copy completions but require arc-disjoint routes in the tagged original gadgets through pooled equal labels, using every arc incident to a survivor; unused balanced port arcs decompose into circuits. Reject loops and duplicates. With q low-to-low and h heavy arcs, retain only (q,h)=(3,12) or (4,13), then check all 121 deletion sets.",
    "progress_signal": "Track the two profiles separately and deduplicate output digraphs across routing choices. A valid routing proves realizability, not minimality: all 12 or 13 heavy witnesses must exist after routing."
  },
  {
    "idea": "For k=4, reroute five arcs of a matched cubic line graph through one shared new vertex.",
    "why": "This merges the two apex-routing proposals. It preserves every old degree, gives the new vertex degree (5,5), and can destroy several formerly disjoint bypasses at once. The five-arc choice makes it costlier than changing columns.",
    "compute": "Use the graph6 base KHaKAD@CH_`o and the hexagonal prism, deduplicating isomorphic bases. After adding an oriented nonadjacent perfect matching B→A, choose five arcs F with distinct tails and distinct heads and replace each x→y by x→z→y. If q counts remaining A→B arcs, require 3≤q≤5: q≤2 gives a separator with z, while the 14+q heavy arcs must fit in a forest on 20 split vertices. Let C be the matched graph minus F. Require C strongly 3-connected. For each deletion of at most three old vertices, surviving heads of F must meet every source SCC of C−S and surviving tails every sink SCC. These tests cover exactly the cases with z deleted and with z present.",
    "progress_signal": "Reject a routing immediately if a retained arc still has four internally vertex-disjoint bypasses avoiding F. For a survivor, test the new contacts individually as well as the old heavy arcs; disrupted old bypasses alone are not a certificate."
  }
]
