[
  {
    "idea": "Join three of the published eight-vertex shores around a central triangle, testing it both bare and guarded.",
    "why": "This is the cheapest new test of the one-word seam near miss: the two shores, either orientation, and the optional guard give at most 128 initial layouts. Each shore must agree with two different neighbors, and the central guard can force three distinct colors without assuming properness.",
    "compute": "Map positions 0–3 and 4–7 to consecutive three-edge spokes, with edge 34 on the central triangle. Reject unintended edge identifications. Enumerate labeled path colors and exact neighbor-color masks with off-path vertices satisfied. Join all three shores, include the central edges and optional guard, then test the union mask at each shared vertex against its final threshold.",
    "progress_signal": "Count central-triangle words surviving the full join, not pairwise matches. No counterexample is known; the logged evidence favors the conjecture. For any zero here or below, supply the final embedding and a checked unrestricted LRAT refutation: exactly one color per vertex and, for every v with t=min(deg(v),3)>0 and every (t−1)-color set S, a clause requiring an open neighbor colored outside S."
  },
  {
    "idea": "Close marked shores around a common hub. Start with three equal-length spoke pairs cut from paths 0–6 or 1–7 of the published shores; then test alternating three- and four-edge spokes using the full path 0–7.",
    "why": "The small cycles reuse two explicit shores. Longer cycles, one-face marking changes, and interior-vertex shores lacking auxiliary certificates are targeted expansions. The proved two-vertex-rung sector closure does not settle a return along an entire spoke.",
    "compute": "Keep only simple disk gluings. Store both spoke words in one labeled palette and a neighbor-color mask for every spoke vertex. Match the entire first spoke at closure; union the two masks at each nonhub vertex and all incident masks at the hub before testing final degrees.",
    "progress_signal": "Measure surviving initial spoke words after a full turn. For the log's separate port-distinct sector backlog, the first comparable workload is the 258 unresolved quadruple classes once the 1,555 source tables are recovered; failure with restricted representatives is not a zero return."
  },
  {
    "idea": "Test simultaneous square replacements in the sharp seam disk, skipping the three suggested two-hole seeds that already have universal shell witnesses.",
    "why": "Only 15 shell vertices need coloring, even when two large fillings share corners or an edge. Multiple holes can rule out different repairs; destroying the old seam word alone proves nothing.",
    "compute": "Choose face-disjoint pairs of adjacent triangles with simple quadrilateral rims and remove their diagonals. Tabulate the fully guarded cuboctahedral filling once: for each of 15 rim patterns enumerate the colors of the eight other cuboctahedron vertices. Each filled wheel requires exactly a proper rim using at most three colors; missing-color guards satisfy its corners internally. The resulting port constraint is nonrainbow. Enforce it at every hole simultaneously. A shell coloring covers exactly the surviving markings contained in its rainbow faces and touching every deficient nonport.",
    "progress_signal": "With left 8,9 colored 13 and right 8,9,a,b,c colored 01232, seam words 01301032, 01302132, and 01200232 work respectively for deleted-diagonal pairs (left 26, left 35), (left 26, right 47), and (left 35, right 47). In each case both rims are nonrainbow, every remaining face is rainbow, and every nonport already passes. Search other window placements for an uncovered marking."
  },
  {
    "idea": "Search for a collar forcing a rainbow inner square. Start with monotone 4-to-8 annuli; then use four independently oriented copies of the eight-vertex hexagonal disk around a 4-to-12 annulus.",
    "why": "One fixed cuboctahedral filling rejects exactly the rainbow rim. Thus a collar must eliminate all 14 nonrainbow patterns. The monotone collar has only 12 ring vertices; the hexagonal tiles add adjacent degree-three tests that can survive assembly.",
    "compute": "For the monotone collars enumerate advances 0≤kᵢ≤7 summing to 8 and markings of the 12 triangles. For the tiled collars use boundary (6,7,4,2,0,3), starting with inner edge 20, radial edges 24 and 03, then vary orientations and marks. Match shared spoke colors and union outer endpoint masks. Test every collar vertex except the four inner ports, which the filling satisfies internally.",
    "progress_signal": "Count attainable nonrainbow rim patterns for each fixed marked collar. Zero is decisive for the assembled graph; rejecting one prescribed pattern is not."
  },
  {
    "idea": "Open three coordinated cuts in a small triangulation: first the 15-vertex three-octahedron attachment, then the 19-vertex sleeved pentagonal junction or its three-capped spherical version.",
    "why": "The octahedral seed is just beyond the exhaustive order-14 marking run. Deleting edges in three branches can remove different neighbor-color witnesses from the same vertex. The intact pentagonal-junction theorem does not cover that operation.",
    "compute": "For the octahedral seed take dual paths of lengths 1–4 from the common face into distinct attachments. For the junction cross the three sides of 23y and continue through the sleeves toward cap faces or the exterior. Verify the merged outer face and guard only surviving triangles. At final minimum degree at least three, a deletion D kills a valid pre-cut coloring exactly when, for some v and color pair S, D contains every edge vu whose other endpoint has color outside S. For lower degrees use the post-cut marking criterion directly.",
    "progress_signal": "For each fixed marking, use each surviving coloring to eliminate every cut it survives. A cut left without any witness after exact exhaustion specifies a candidate; three separately survivable cuts do not certify their union."
  },
  {
    "idea": "Open the paper's three-block triangulation B along a growing hole or a short dual claw, distinguishing protected degree-four vertices from vertices deliberately reduced to degree three.",
    "why": "This targets a known conflict across three blocks, but the paper's proper-coloring obstruction is not an obstruction here. The useful constraints are the neighborhoods actually preserved or reduced by the opening.",
    "compute": "Recover the labeled facial embedding first. Start with shallow openings at ab or v8–v9, then shortest simple-disk claws reaching all three blocks. In the protected variant cross no edge incident to the nine distinguished vertices. In the reduction variant verify each claimed three-neighbor set after deletion. For a chosen protected set P, enumerate U containing P and guard every bounded face avoiding U. This saturation suffices for markings avoiding P: taking U to be the previously untouched vertices preserves them and only adds rainbow requirements.",
    "progress_signal": "Test every actually untouched vertex. A saturated marking with no unrestricted witness is meaningful; failure only after forbidding monochromatic edges or four-color neighborhoods is not."
  },
  {
    "idea": "Join pentagonal fillings on a cyclic dodecahedral scaffold: first delete one vertex and fill the nine remaining pentagons, then split a three-edge star and fill all twelve.",
    "why": "These scaffolds retain cycles of shared constraints absent from the proved junction trees. They rank later because independent markings and orientations give many fillings even at depth one.",
    "compute": "Start with marked wheel caps and oriented junctions with two wheel-cap children. Tabulate labeled five-port words with all five actual neighbor-color masks and every internal vertex satisfied. Join on scaffold vertex identities, keeping the three split-center copies distinct in the slit version. At each scaffold vertex union all incident masks and use its final degree.",
    "progress_signal": "The 107 sufficient profile sets can discharge positive instances cheaply. Only emptiness of the full exact join for a specified set of fillings and orientations warrants expanding the graph for refutation."
  }
]
