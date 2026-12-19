[
  {
    "idea": "Search the entire last (4,14) profile before choosing a vertex pairing.",
    "why": "One expansion test covers every admissible pairing, including the three-path and directed-core proposals. A certified exclusion would settle this order for k=4. No counterexample is currently reported; the small-order evidence favors the simultaneous-degree conclusion, not a general proof.",
    "compute": "Use 14 rows and 14 columns, seven of degree 5 and seven of degree 6 on each side. Put a four-edge matching in the low–low block and an 11-edge forest in the high–high block. Enumerate forest orbits with three components counting isolates and m+L≤9 per nontrivial component. Solve the mixed blocks jointly with the witnesses: every row set U of size 1 through 10 needs |N(U)|≥|U|+4; each forest edge xy needs equality for some U containing x with no other neighbor of y in U. Start with the (5,5,4) three-path case: the Q-ended five-path forces tail-side sizes (4,6,6,4), and the P-ended path forces the dual sizes.",
    "progress_signal": "For a survivor, contract a mixed perfect matching M. For edge xy, the rows matched to N(U) outside M(U)∪{y} are its three-vertex separator. Publish adjacency and all 470 connectivity checks; arcs leaving a degree-4 tail or entering a degree-4 head are certified by deleting its other three neighbors. For exclusion, retain checked proofs and forest-orbit coverage."
  },
  {
    "idea": "Search the complete one-remainder (3,14) profile using its forced path witnesses.",
    "why": "This covers a whole profile with only two heavy components and fixes all seven witness sizes on the larger one before adjacency is filled. The hub-identification and marked-matching proposals are the same search.",
    "compute": "Use eight high rows and seven high columns. Place an eight-vertex path and a seven-vertex tree with four rows, three columns and at most three leaves. Add one missing high–high edge f for the future hub. Put a two-edge matching in the low–low block. Low degrees are 4, high row degrees are 5, and high column degrees are six 5s and one 6. Require |N(U)|≥|U|+3 for row sets of sizes 1 through 11 and a tight unique-neighbor witness for each of the 13 tree edges. Along the path from its row leaf, require witness sizes (3,8,5,6,7,4,9). Contract a perfect matching containing f and otherwise only mixed edges.",
    "progress_signal": "Count surviving (tree,f) orbits after joint witness feasibility, not just individual cut tests. A positive result needs the contracted adjacency, 13 two-vertex separators and all 106 connectivity checks; a checked zero across all orbits excludes this profile."
  },
  {
    "idea": "Screen fixed two-copy splices locally before constructing any full graph.",
    "why": "Two small tables can reject whole families of bijections: 7,056 port pairs for the intact (3,18) seed splice, and 210 removal choices per copy for the asymmetric (4,28) control splice. Both plant critical boundary arcs.",
    "compute": "For seed masks (164,305,168,338,329,196,148,38,11), enumerate exit and entrance triples T,H covering {0,6,8} in their union. Every seed arc needs a local sole-crossing cut (X,S,Y), |S|=2, with T disjoint from X or H disjoint from Y. This test is exact for intact copies: both deletions must be local, and the untouched copy lies wholly on one side. For control masks (356,712,1283,534,108,89,51,12803,9733,3210,6420,13352,10448,6560), remove a four-edge matching from the heavy path. Reject the choice if any retained heavy arc has four internally vertex-disjoint bypasses within that modified copy. Pair surviving choices and enumerate the two cross-bijections independently.",
    "progress_signal": "Report passing port pairs and surviving removal choices separately: the first test is exact, the second only necessary. Verify assembled survivors on all 172 or 3,683 deletions respectively, with a criticality witness for every arc."
  },
  {
    "idea": "Start the zero-remainder (3,14) search with the balanced directed-core case, then remove the matching restriction.",
    "why": "The smallest balanced case has ten heavy arcs. A perfect matching among them gives a cheap canonical representation without the bidirected-core assumption that supplied bypasses in earlier searches.",
    "compute": "Reserve q_i→p_i on seven pairs, orient a three-edge forest on the indices to give the other q_i→p_j arcs, and choose three matching P→Q arcs. Select sole-crossing cuts for all ten heavy arcs before completing the two loopless within-part degree tables; final degree pairs are (3,4) and (4,3). To cover the rest, enumerate heavy forests directly for (p,q)=(6,8),(7,7), with 3≤ℓ≤12−q and q+ℓ≤h≤12. Require light arcs to form a matching when ℓ=3, not for every ℓ. Apply the size-three leaf filter and its dual before joint cut solving.",
    "progress_signal": "Separate exclusions of the perfect-matching case from exclusions of full (p,q,ℓ,h) profiles. A survivor needs labeled adjacency, all 106 deletion checks and one sole-crossing cut per heavy arc."
  },
  {
    "idea": "Plant complementary leaf witnesses in the zero-remainder (3,16) double-star family.",
    "why": "Unlike the excluded two-remainder construction, this host supplies pairs of leaves with a common neighbor on both shores. It tests the size-three witness mechanism directly, with only nine heavy cuts left to choose.",
    "compute": "On eight P and eight Q vertices, for i=0,3 put q_i→p_i,p_(i+1),p_(i+2) and q_(i+1),q_(i+2)→p_i; add q6→p6. Use three matching P→Q arcs and final (out,in) pairs (3,4) on P, (4,3) on Q. For q1→p0 fix X={q1,q4,q5}, S={p3,q7}; for q3→p4 fix Y={p4,p1,p2}, S={q0,p7}. Select the nine other cuts jointly and enumerate the within-shore degree completions respecting their forbidden crossings.",
    "progress_signal": "The first useful count is how many joint cut choices admit both degree tables. Do not reject a choice on its first disconnected completion. A counterexample needs all 11 cuts and all 137 connectivity checks."
  },
  {
    "idea": "Splice two protected seed cuts at (3,18), freeing the internal adjacency rather than preserving the seed.",
    "why": "This plants eight witnesses before solving: two internal cuts and six boundary cuts. It avoids the mandatory quotient arc that defeated the earlier split and is distinct from splicing intact copies.",
    "compute": "In each nine-vertex bag put X={1,3,4,8}, S={0,6}, Y={2,5,7}. In A allow only 1→5 from X to Y; in B allow only 5→1 from Y to X, requiring both arcs to be heavy. Use a three-edge matching in each direction between bags. No B→A arc may start in Y_B or end in Y_A. Require both semidegrees at least three, forbid (3,3), and select a sole-crossing two-deletion cut for every other heavy arc.",
    "progress_signal": "After deleting S_A there must be just one entrance to Y_A; after deleting S_B just one exit from Y_B. Each boundary arc is certified by deleting the other two matching tails. Require the remaining heavy witnesses and all 172 connectivity checks before accepting."
  },
  {
    "idea": "Search a 13-vertex terminal gadget whose four-copy assembly has 43 vertices.",
    "why": "The virtual terminal triangle makes external bypasses testable on one copy. Start with the cheaper fixed-degree gadget; the same test also covers more flexible cut-preserving pieces.",
    "compute": "Use three terminals and ten private vertices. Start with a strongly connected private subgraph, five private vertices of each degree type (3,4),(4,3), and one real incoming and outgoing arc per terminal. There are no real terminal–terminal arcs. More generally, allow positive terminal incidences and require surviving terminals to reach each other in the real piece after deleting up to two terminals. Add a virtual bidirected terminal triangle. On this augmented piece check all 92 allowed deletions and require a failure witness after removing each real arc. Glue four real copies at corresponding terminals, discarding the virtual arcs.",
    "progress_signal": "A local witness transfers because every outside excursion uses only terminals; an intact other copy realizes the virtual connections needed for connectivity. Publish the piece and terminal labels, then independently check the assembled degree pairs, all 947 deletions and real-arc witnesses."
  },
  {
    "idea": "Expand the shores, not the separator, of the seed's 1→5 cut.",
    "why": "This keeps a genuine heavy witness while allowing its neighboring fibers to change. The previously obstructive 1→4 quotient arc stays inside the tail side.",
    "compute": "Using the nine seed masks above, leave fibers F_0,F_6 singleton and give every other fiber size t=2 first, then t=3. Allow loopless internal arcs; between fibers realize exactly the seed's ordered pairs. Realize 1→5 by a single heavy arc e. Its cut has separator F_0∪F_6 and tail side F_1∪F_3∪F_4∪F_8. Solve jointly for degrees, absence of (3,3), and cuts for all other heavy arcs, enforcing disjoint tail sides at a common heavy head and the dual condition at a common tail.",
    "progress_signal": "Record which other heavy arcs can coexist with the planted cut in one completion. Accept only with labeled adjacency, every criticality witness and all 137 or 277 connectivity checks for the stated t."
  },
  {
    "idea": "Use partner reversal at (3,18) only after planting a heavy cut.",
    "why": "The earlier symmetric completions had no critical heavy arc. Here one is forced, and reversal roughly halves the number of remaining witness choices.",
    "compute": "Exchange eight pairs a_i,b_i by τ, fixing terminals s,t; require u→v iff τ(v)→τ(u). Give each pair opposite degree types (3,4),(4,3), and both terminals (4,4). Make a0 type (4,3) and a0→b0 the sole A→B arc. Use exactly two light arcs, an internal A arc and its partner in B. The 18 heavy arcs must form two trees on 20 split vertices. Both trees are invariant, so the second needs a fixed heavy b_i→a_i. Choose one two-deletion witness per heavy-arc orbit and obtain its partner by reversing the cut.",
    "progress_signal": "Count invariant forest orbits admitting joint witnesses, not merely degree-feasible symmetric completions. A survivor must pass all 172 deletions and exhibit every heavy cut, including the planted separator {s,t}."
  },
  {
    "idea": "Try sheet lifts of the degree-correct k=4 controls last, filtering by disjoint bypasses before testing connectivity.",
    "why": "These finite families can break base bypasses without changing degrees, but their search spaces are much larger than the local splice tables and no heavy witness is guaranteed.",
    "compute": "For base masks (86,169,312,564,45,30,1173,2154,3649,3458,2881,1922), lift to three sheets, keeping nonheavy arcs within sheets and assigning a permutation to each of ten heavy arcs: at most 6^10 assignments before symmetry. Alternatively, two-lift the 14-vertex control above with one bit per arc; normalize the 13 heavy-path bits to zero by vertex sheet relabeling, leaving 50 bits. Reject an assignment whenever four internally disjoint base bypasses lift from a tail copy to the head copy of the tested arc.",
    "progress_signal": "Passing the bypass filter is not a criticality certificate. Require explicit permutations or bits, a separator for every lifted heavy arc, and all 7,807 deletion checks at n=36 or 3,683 at n=28. A timeout excludes nothing."
  }
]
