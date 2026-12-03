[
  {
    "idea": "Search asymmetric two-hole disks obtained by branching the dual cut of a bandwidth-three stack. Start with 16–24 vertices and an induced dual tripod with arm lengths 1–4. Open the tripod as the outer face and place the two holes beside different arms.",
    "why": "This targets the strongest exclusion in the log: a missed parity rectangle requires a connected uncovered component of order at least eight, not merely eight uncovered vertices in total. The all-length stack certificate covers path cuts, not branched cuts. No counterexample is established; the reported evidence favors the conjecture in the tested families.",
    "compute": "Retain simple outer boundaries and face-disjoint triangle pairs for the holes. Prioritize guard masks with a connected uncovered component of order at least eight meeting neighbors of both rims. For each pole orientation, enumerate frame maps satisfying the marked-triangle and uncovered-star tests. Record the two rim types jointly, with E={A,B,C} and O={A,B,D}.",
    "progress_signal": "A joint support disjoint from an entire specified parity rectangle, not merely smaller than its projected product. For any miss here or below, publish the parameters and facial walks, check simplicity and triangular bounded faces, and independently certify unrestricted UNSAT: exactly one color per vertex and, for each positive threshold t and each (t−1)-color set S, a clause requiring some neighbor color outside S. Use no boundary pins or properness clauses."
  },
  {
    "idea": "Compose the nine-vertex correlated frame recursively, starting with a depth-three chain rather than a large branching search. Use F with outer cycle 0283, holes L=0173 and R=1487, and triangles 016,024,046,146,248,357,358,578.",
    "why": "Three copies already give eight connected uncovered vertices: the common edge 03 joins the three copies of vertex 6 through 0 and the three copies of vertex 5 through 3. The four-vertex interface makes exact composition cheaper than enumerating maps of the assembled graph.",
    "compute": "Fill every R with a guarded path of length 2 or 3. Map each child's 0283 to its parent's 0173 in that order; end the last L with an unguarded diagonal. Then vary orientations, terminal fillings and depth, reusing identical tables. Keep four labeled boundary colors and four neighbor-color masks. Union masks at seams and test a vertex only when its neighborhood is final; a child's vertex 2 need not pass its standalone test.",
    "progress_signal": "Calibrate on one isolated F: diagonals 07 in L and 47 in R, with both triangles guarded in each hole, leave exactly the joint type DB. The search target is an empty root table after testing all four root corners with their colors free."
  },
  {
    "idea": "Repair a verified five-color seed, starting one face short of a near-triangulation. Use K_{2,4} with poles p,q, cyclic tips r0,…,r3 and matching edges r0r1,r2r3. Leave p r3 q r0 outer and fill p r1 q r2.",
    "why": "The seed has an exact contradiction: each degree-three tip forces the poles to differ and its mate to avoid both pole colors, so p sees at most two colors. The seed has two quadrilateral faces and is not a counterexample. Filling just one isolates exactly how that contradiction can disappear.",
    "compute": "First try bandwidth-three stacks of orders 12–18 with one edge deleted, in every quadrilateral-rim identification. Normalize p=0,q=1: the unchanged stars at r0,r3 force r1,r2 into {2,3}. For each filling state satisfying its noncorners, try all 16 color pairs (a,b) on (r0,r3); add {a,b} to both pole masks, {a} to r1's and {b} to r2's. For larger matching seeds or independently verified Figure 8 seeds, first try dual cuts and face repairs that preserve an unsatisfiable core of seed-star tests; check each final-star implication by exact local enumeration.",
    "progress_signal": "Zero closing rows for a specified one-gap filling, or a triangulated repair whose final stars imply every test in a verified unsatisfiable seed core. Failure to preserve a core is not grounds to reject a repair."
  },
  {
    "idea": "Use the exact six-list filter of the marked (H1 H1 V0 V0)^6 annulus against new caps. Start with the slit 20-vertex stack: delete the nine successive edges of (2,4,5,7,8,10,11,13,14,16), exposing rim (1,2,5,8,11,14,17,16,13,10,7,4).",
    "why": "Only 24 rim identifications are needed for the first cap, which has eight connected unguarded interior vertices. Unlike rejection of one prescribed word, the list filter decides extension for every cap word without enumerating annulus colorings.",
    "compute": "Enumerate rim words c realizable while testing all cap nonrim vertices. Require cyclically adjacent colors to differ. For j modulo 6 set L_j={0,1,2,3} minus {c[2j],c[2j+1],c[2j+2]}, with rim indices modulo 12. Test whether the six-cycle can choose adjacent-distinct representatives from these lists. Missing-color guards satisfy every rim vertex. Next try the guarded-ear cap on the remaining 11-gon with two guarded-path collar cells, or the triangulated nine-gon cap with first band word (IOIOIOO)^3.",
    "progress_signal": "As controls, (012)^4 fails the list test and (01)^6 passes it but fails the guarded ear. A candidate requires every realizable word of one fixed cap and identification to fail."
  },
  {
    "idea": "Replace F's two path holes by one hexagonal filling: delete edge 17, keep the eight triangles and outer face 0283, and fill h=(0,1,4,8,7,3) with a triangulated annulus leading to a pentagonal wheel.",
    "why": "This retains three exact constraints while changing the interface: the unchanged stars of 6, 2 and 5 require 014, 048 and 378, respectively, to be rainbow. A six-port cap can correlate these triples in ways that two independent parity paths cannot.",
    "compute": "Enumerate simple cyclic bands with six outer and five inner advances, starting unmarked and then varying annulus and wheel guard masks. Tabulate filling states by the six labeled rim colors and contributed neighbor masks, testing only filling nonports. Filter by the three rainbow triples, join to the frame, and test the six final port masks. Do not import F's old six-pair relation.",
    "progress_signal": "One specified advance word and guard mask leaves no closing state across all 4^6 rim words."
  },
  {
    "idea": "Use the paper's 36-vertex triangulation B as a nine-hole frame. Delete vertices 3,5,9 in each G14 copy, choose one exposed quadrilateral as outer, and fill each other quadrilateral with either an even guarded path or an unguarded four-spoke hub. Guard surviving original triangles.",
    "why": "The paper's proper-color obstruction supplies a joint restriction across nine rims, and the proposed sweep has only 9·2^8 specifications. On a proper rim the even path excludes D and the hub excludes A; neither fact by itself rules out an unrestricted map.",
    "compute": "Verify the punctures on the transcribed embedding. Skip any specification in which every frame vertex is already covered by a guard or guarded path: temporarily put a hub in each even-path hole and a diagonal in each unguarded-hub hole. A proper planar four-coloring then supplies compatible rim types, and the covers satisfy the corners. Run the unrestricted final-graph test on remaining specifications.",
    "progress_signal": "An uncovered frame-star test eliminates every remaining joint assignment for one specification. The absence of a proper coloring of a desired type is not a certificate."
  },
  {
    "idea": "Join two pentagonal caps along a shared edge in the northeast-diagonal grid [0,6]×[0,4]. At origins (1,1) and (2,2), open pentagons with offsets (0,0),(1,0),(2,0),(2,1),(1,1).",
    "why": "The shared edge fixes the relative colors of two endpoints, while neighboring grid stars can remove joint states without changing either cap's projection. This is not the previously closed sequence of pentagonal collars.",
    "compute": "Fill each hole with a guarded pentagonal wheel inside a five-cell collar. Cache cap tables for the diagonal and guard choices, retaining labeled outer colors and actual masks. Keep the exterior grid fixed first. Join both endpoints of the common edge on identical colors, union both cap contributions with the grid contributions, and test every grid star at its final degree.",
    "progress_signal": "An empty join over all relative color permutations for one fixed pair of caps and grid, not just an incompatible pair of singleton positions."
  },
  {
    "idea": "Test five correlated F caps against the proposed odd outer ring. Dissect the inner dodecagon into quadrilaterals (z0,z[2j+1],z[2j+2],z[2j+3]) for j=0,…,4 and place an independently oriented, path-filled F in each.",
    "why": "The odd ring has an exact rejection that the original marked annulus lacks: on an alternating inner word, its five tips must properly two-color a five-cycle. This ranks below the six-list search because five cap choices must compose and rejecting the alternating orbit alone is insufficient.",
    "compute": "Use outer cycle v0,t0,…,v4,t4 and triangles v_i p_i q_i with p_i=z[2i], q_i=z[2i+1]. Set w_i=q_i for even i and p_(i+1) for odd i, modulo five. Join t_i to w_i and fan the gap arc from v_(i+1) if w_i=q_i, otherwise from v_i. Guard only v0 p0 q0 in the ring. Compose the five cap tables on identical seam colors, including the common z0, then join the ring and test union masks.",
    "progress_signal": "The alternating orbit must disappear as a control. Only elimination of every dodecagon word for one fixed set of five fillings warrants a counterexample check."
  }
]
