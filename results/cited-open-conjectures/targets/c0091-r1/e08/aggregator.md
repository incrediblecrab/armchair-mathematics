[
  {
    "idea": "Replace A in the A,B,C,C,C near miss while keeping the other four sites fixed.",
    "why": "The evidence still favours four colours. This is the cheapest targeted search: the unchanged sites give an exact rejection test reusable for every replacement, and order 18 is the first fragment size outside the K5 census.",
    "compute": "Tabulate the residual B,C,C,C boundary on four colours, allowing every site to split. Generate replacements in two ways: match three ports of the nine-vertex subdivided-K4 cap to three ports of a cap of order 9–15; or open a nonbridge edge of A with nonport ends, add three or four six-track rungs, then join two nonadjacent original-track ends. Try every remaining port order. Skip ordered tables containing a catalogued minimum; otherwise intersect with the endpoint-reversed residual table on a common palette.",
    "progress_signal": "A table containing none of the 7,116 minima is new; an empty intersection proves four-failure. For that wiring, extend the planted boundary ((0,1),(0,2),(0,3),(0,4)), or test unrestricted feasibility if planting fails. Retain the expanded colouring and a checked four-colour refutation."
  },
  {
    "idea": "Search consecutive width-six rung runs between explicit shores, then summarize their frontier actions.",
    "why": "The width-five fixed point and one-rung-per-excursion result do not settle consecutive rungs. Fixed shores make it inexpensive to test the first missing cases before attempting unrestricted saturation.",
    "compute": "Start with the exceptional pentagon and subdivided-K4 shores: on each, attach one terminal to a new triangle and use the other two corners as terminals. Try all six-track bijections and rung words of lengths 2–5. Also try two parallel triangle–square controls with cross-copy rungs, starting with wire pairs (0,3),(1,3). At a rung the two promised exterior colours become the new vertex colours; enforce proper edges and exactly two neighbour colours at both vertices. For longer runs retain smaller four-tables only within the same ordered endpoint partition and unrestricted witness pattern.",
    "progress_signal": "A new retained frontier state advances the search. A hit requires a simple connected closure with a reconstructed unrestricted colouring and an empty four-table, verified on the expanded graph. A fixed point excludes only the shore and transition family actually searched."
  },
  {
    "idea": "Enumerate planted five-sheet cyclic covers of the exceptional 14-vertex graph H.",
    "why": "Every source- and sink-free orientation gives a five-colouring upstairs, while H has no colouring to pull back. The first batch has only 128 orientations and needs no unrestricted solver.",
    "compute": "Use the log's subdivision numbering. Direct (0,1,6,2,8,3,5) and the pentagon cyclically; orient each of 0–4–2 and 1–7–3 consistently in either direction and choose the five spoke directions independently. Replace u→v by (u,t)(v,t+1) modulo five. The directed 7-cycle proves connectivity. Then broaden to all source- and sink-free orientations modulo reversal and base automorphisms, retaining connected lifts. Give all 70 vertices independent four-valued variables; forbid equal edge ends and require exactly one equal pair per neighbour triple.",
    "progress_signal": "One checked UNSAT proof certifies minimum exactly five for its orientation: the sheet colouring t sees both t−1 and t+1. Failure of shift-symmetric colourings alone proves nothing."
  },
  {
    "idea": "Repair the triangle–square obstruction and H by substituting Heawood-minus-a-line at selected vertices.",
    "why": "There are only 2^10 and 2^14 substitution masks before pruning. Unlike the bipartite result, this tests whether repairing a nonbipartite obstruction restores unrestricted feasibility before four-feasibility.",
    "compute": "Attach each selected vertex's former edges to the three point ports. Visit masks in increasing size. Prune supersets of a four-feasible mask: the monochromatic-port Heawood extension preserves that colouring, even at adjacent substitutions. On each four-failure, select the equal neighbour pair at every vertex, contract those equalities, and impose inequalities on original edges and between each singleton and its pair. Do not prune supersets merely because no loopless quotient exists.",
    "progress_signal": "A four-UNSAT mask with a loopless quotient is a hit. Publish the base, mask, expanded quotient-class colouring and checked four-colour refutation."
  },
  {
    "idea": "Test simultaneous five-port cap compatibility at the six sites of K6, using two distinct planting templates.",
    "why": "Pairwise cap compatibility does not imply compatibility on all fifteen joins. A planted palette avoids unrestricted search, but the six-site tuple space makes this costlier than the fixed-shore tests.",
    "compute": "First use caps admitting ports 00000 against exterior 12345. An 11-vertex seed has edges sa,sb,tc,td and an additional two-edge path on each of sa,tc,ad,bd,bc in that order; colour the five midpoints 0, a,b,c,d colour 1, and s,t colour 2. Rename at each site to plant six colours. Separately keep site ∞ a pentagon: modulo five, site i sends i toward ∞ and i+(1,3,2,4)[d] toward i+d for d=1,2,3,4; ∞ sends i+1 toward i in cyclic order. Require at least one nonpentagon cap in this template. Within each prescribed role retain planting-compatible minimal four-tables. Solve all six tables jointly with reversed endpoint pairs on every join.",
    "progress_signal": "A compatible row choice eliminates every tuple accepting those same six rows. An incompatible tuple counts only with its ordered caps, expanded planted colouring and checked full-graph four-UNSAT proof; a six-colour witness suffices."
  },
  {
    "idea": "Generate larger K5 sites recursively by composing four planted fragments along K4.",
    "why": "This preserves a five-colouring at every depth and can generate tables beyond order 16. The expense is four-way table composition, but inclusion pruning can exclude an entire recursive family.",
    "compute": "Start with A,B,C. A positive fragment has constant inside port colour and the other four colours outside; a negative fragment reverses those pairs. Join four same-sign children on K4, leaving one port per child. Distinct child labels give the opposite sign on the exposed ports. Compose full four-tables without imposing the planting, matching reversed pairs before projection. Keep inclusion minima by sign with port permutations and construction backpointers. Test five same-sign fragments on K5 after each round.",
    "progress_signal": "Prioritize closures involving a derived table containing no catalogued minimum. An empty closure gives a rebuildable planted candidate for direct four-UNSAT certification. Stabilization under all compositions and port orders without such a failure excludes every depth of this family."
  },
  {
    "idea": "Test toroidal grid duals for a four-colour obstruction arising from nonzero periods.",
    "why": "This offers a small first instance and an exact diagnostic distinct from the planar pentagon census. Its lower priority is that unrestricted feasibility is not planted.",
    "compute": "Triangulate the 5-by-5 toroidal square grid with southwest–northeast diagonals except for flips at (0,0) and (1,2), then vary the mask and dimensions while retaining adjacent dual pentagons. Give each dual edge a nonzero F₂² label, require exactly two distinct labels at each vertex and zero sum around each face. Test the period sums on two homology generators. Both periods vanish exactly when the labels integrate to a four-colouring.",
    "progress_signal": "Feasible face equations with only nonzero period pairs isolate a global obstruction. For any zero-period UNSAT instance, seek a loopless equal-pair quotient. Retain the dimensions, mask, expanded witness and checked zero-period refutation."
  },
  {
    "idea": "Search rings with three edges per seam using opened obstruction and near-miss tiles.",
    "why": "The ring exclusion concerns two-edge seams. Three-edge interfaces can retain different restrictions, but their larger transfer relations favour short mixed rings first.",
    "compute": "Make tiles by keeping two spokes of H, exposing the other three on each shore and adding two left–right rungs; or delete two vertices at distance at least three from H or A,B,C,C,C when the remainder is connected. Start with two- and three-tile rings and all seam bijections. Record both endpoint colours of each wire in traversal order. On one common four-colour palette, the Boolean product closes exactly when its diagonal is nonempty. Test unrestricted feasibility only on simple connected four-failures, branching on each used colour and one fresh colour.",
    "progress_signal": "An empty four-diagonal paired with an explicit unrestricted vertex colouring is decisive. Retain tile parameters, seam permutations and a replayable empty-diagonal certificate; an empty five-diagonal alone is not grounds to discard the ring."
  }
]
