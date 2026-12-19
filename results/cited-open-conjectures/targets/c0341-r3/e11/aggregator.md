[
  {
    "idea": "Test triangular gluings with full boundary laws. Start at k=5 with matched pairs from the 26 reported cut-irreducible pentagonal bipyramids; then attach several to one bipyramid or to the four faces of K4. Try the larger k=4 bipyramid/octahedron library afterward.",
    "why": "This has the cheapest unrestricted test: 128 terminal masks per bipyramid and only eight probabilities to match per face. Individual colorability is known; simultaneous compatibility is not. No counterexample is established by the log.",
    "compute": "Glue cores along facial triangles with matching labels, then install each shared path pair once. Write M=2k+1 and g=M+2. In each block use rational mask masses totaling M, vertex marginals k, and p_e−1≤k−r_e≤p_e, where r_e is joint endpoint mass. Equate all eight trace masses on each seam, using one central distribution for every attachment. Cache repeated face laws. Check odd girth by parity-double-cover BFS.",
    "progress_signal": "A common law colors the assembly after denominator clearing. For an incompatible tuple, publish labels and face maps, and verify kW>MA for explicit vertex weights of total W by computing the maximum independent weight A across the triangle separators."
  },
  {
    "idea": "Search non-cut k=4 lifts of the two k=3 icosahedral seeds 432434111134112233132212414344 and 123421144244123221424442324443, in the log's edge order.",
    "why": "The two-defect construction costs at most 2,048 cuts per chosen face pair and seed. The second seed reached 30/13; the first supplies a tight pentagon for a broader second pass. Neither a non-cut increment nor persistence of a restricted-palette obstruction proves failure.",
    "compute": "Set q=p+1_X. First take X to be a cut symmetric-differenced with the primal edges crossed by a shortest dual path between faces at distance at least three. Then, for the first seed, try other non-cuts meeting {3,27,24,26,4} in exactly four edges. Deduplicate q. Keep exactly the lifts in which every old 9-cycle uses a lengthened branch: even on X, odd off X. Discard lifts reducible to any certified colorable profile. Test the rest on all 4,096 masks with total mass 9, marginals 4 and q_e−1≤4−r_e≤q_e.",
    "progress_signal": "An eligible lift outside the known cut lifts is worth pricing. A hit requires explicit X and vertex weights with 4W>9A, verified by terminal enumeration and fixed-endpoint path optimization."
  },
  {
    "idea": "Test unrestricted laws on tight C9 seams. Start with pairs of disks cut along the odd branches of pentagon (3,27,24,26,4) in 432434111134112233132212414344. Then attach disks to the three lens faces around one facial triangle of 332111344344331323434123411142.",
    "why": "Use full laws rather than retrying the proposed fixed-weight sharp-disk packings. In a tight 23:10 witness coloring, at most two of 23 colors have a nonmaximum trace on any C9, so one central maximum set has maximum traces on all five proposed seams. Every particular size-four trace occurs on a tight witness leaf with 7A>3W: its unique missed rim edge is missed by W−2A color mass, while at most 4W−9A mass has smaller traces, in units scaled to total W.",
    "compute": "Try both disk sides and all dihedral alignments. Match rational masses on all 76 independent rim subsets, with total 7 and vertex marginals 3; retain smaller traces, whose exact deficit satisfies Σ_R(4−|R|)x_R=1. For a lens host, couple each rim table to the endpoint-pair marginal of one common 4,096-mask host table. Tight odd rims preserve odd girth: a shorter excursion than the rim arc of the same parity would close with the other arc to an odd walk shorter than nine.",
    "progress_signal": "Disjoint projected laws for two disks, or simultaneous infeasibility for three individually compatible disks, warrants extracting weights. Publish sides, twists and an exact 3W>7A certificate priced conditional on the rim traces."
  },
  {
    "idea": "Repair turns in the t=0 single-path icosahedral reference, rather than only stretching edges. Split one to four degree-five terminals into consecutive blocks of sizes two and three joined by a length-two path.",
    "why": "The seed's 22/9 exceeds 7/3, but its odd girth is only seven. One split can repair several seven-cycles that share a turn without sharing an edge. Combining splits with residual stretches is distinct from the reported edge-only repair test.",
    "compute": "Mark each original seven-cycle crossing a split. Enumerate inclusion-minimal sets of original paths hitting every unmarked seven-cycle and lengthen those paths by two. This criterion is exact: an odd cycle of length at most seven projects to an old odd closed walk, losing an even number of edges. Deduplicate against tested profiles. Price the unrestricted rational dual over at most 16 split terminals, optimizing private path interiors with endpoints fixed.",
    "progress_signal": "Record the split blocks and stretches for any survivor with odd girth nine and verified 3W>7A. Merely retaining a large fraction of the seed's original weight ratio is not a hit."
  },
  {
    "idea": "Couple three obstructing pentagons in a triangulated cylinder at k=3, with five terminals per ring and one hub capping each end.",
    "why": "The middle separator carries a law on five terminals, stronger than a triangle test, while each band still needs only 1,024 masks. The search target is two bands imposing incompatible laws, not three repetitions of the known cut-palette obstruction.",
    "compute": "Use ring labels dihedrally equivalent to (4,3,4,4,3). Join position j in one ring to j and j+1 modulo five in the next. Enumerate eligible labeled caps and bands up to symmetry before combining them. Use total mass 7, marginals 3 and 3−p_e≤r_e≤4−p_e in each bag; equate all 32 trace masses at each shared ring. Check the assembled expansion's odd girth, not just each band's.",
    "progress_signal": "An empty intersection of extendible middle-ring laws identifies a specific assembly. Report all labels and verify 3W>7A by independent-set pricing along the same bag chain."
  },
  {
    "idea": "Search outside the convex hull of cut lifts on the nine-terminal core formed by adding one vertex adjacent to all four corners of each rectangular face of a triangular prism.",
    "why": "Every eligible k=3 profile on this core is covered by the log. This makes a stronger k=4 exclusion possible than subtracting individual cuts, and the final unrestricted LP has only 512 masks. The expensive part is the 21-dimensional hull search.",
    "compute": "Let P_j be the hull of eligible integer profiles at k=j and D the hull of the 256 cuts. Search for integer q in P_4 outside P_3+D using exact separation: in direction c the lift bound is max_{p∈P_3} c·p + max_{δ∈D} c·δ. Enforce eligibility by the signed-cycle inequalities. Test outside points with total mass 9, marginals 4 and 4−q_e≤r_e≤5−q_e.",
    "progress_signal": "Proving P_4⊆P_3+D excludes this whole core at k=4 by convexity. A separating direction only identifies a survivor; falsity requires explicit q and verified 4W>9A."
  },
  {
    "idea": "Seek an exact quadratic mask certificate on the planar line graph of the pentagonal prism at k=3, fixing labels (4,4,1) on one incident-edge triangle.",
    "why": "This tests the occupancy penalty behind the nonplanar K8 witness on a planar core with 15 terminals. The fixed triangle gives a 4-cycle, and every coefficient certificate can be checked on just 32,768 masks. The joint search over labels and coefficients is the cost.",
    "compute": "Enforce odd-girth eligibility on the 30 core labels. Search integer coefficients |b_i|≤3, |c_e|≤2. Compute B=max_X(Σ_{i∈X}b_i+Σ_{ij⊆X}c_ij), summing pair terms only on core edges. Put l_e=max(0,3−p_e), u_e=4−p_e. Test 3Σb_i+Σ_e min(c_e l_e,c_e u_e)>7B.",
    "progress_signal": "Publish labels, exact odd girth, coefficients and B. The strict inequality itself rules out every fractional target law by summing the mask bound; expanded-graph weights with 3W>7A provide a second check. No hit excludes only the bounded coefficient search."
  },
  {
    "idea": "Stretch heptagonal sharp graphs to leave two exceptional 11-faces, then cap both with labeled paired-path hubs.",
    "why": "At depths d=3 through 8 this is a finite alternative to the tested perfect-matching stretches. Two exceptional faces defeat the stated unmarked-cut lift, but the uncapped graph still falls short, so unrestricted weights on the caps matter.",
    "compute": "Stretch d+1 edges by two. Require every old seven-cycle to be hit, exactly two faces to contain two stretches, and all others one. In each exceptional face join a new hub to each rim vertex by paths of lengths 2p and 9−2p. Add a pair only when 9−d_odd≤2p≤d_even for the current endpoint parity distances, so interactions with earlier spokes and the first cap are included. Price surviving graphs with the unrestricted rational dual.",
    "progress_signal": "Retain a hit only with the expansion sequence, repaired edges, both cyclic spoke-label lists, and integer weights giving 3W>7A under exact maximum-independent-weight computation."
  },
  {
    "idea": "Use different icosahedral profiles on the two sheets of a planar branched cover, reserving the 24-terminal pricing cost for lifts that cannot pull back a base coloring.",
    "why": "This keeps the inequivalent near-extremal seeds but removes the automatic coloring of an identically labeled cover. A discrepancy between sheets only rules out pullbacks, which makes this a lower-priority unrestricted test.",
    "compute": "Cross-glue two copies along a shortest dual slit between opposite faces. Above uv with u<v, take the label from the sheet containing u, using 332111344344331323434123411142 on one sheet and 432434111134112233132212414344 on the other, up to relative icosahedral symmetry. Require two lifts of some edge to differ in label by at least two, check odd girth at least nine, and discard cut-reducibles. Price the full 24-terminal mask LP, using exact column generation or enumeration.",
    "progress_signal": "A certificate must specify the slit, symmetry and lifted labels and separate all masks, including sheet-asymmetric ones. Verify the resulting weights by exact path pricing and 3W>7A."
  }
]
