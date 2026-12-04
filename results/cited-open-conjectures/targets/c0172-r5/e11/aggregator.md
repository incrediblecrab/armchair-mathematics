[
  {
    "idea": "Replace the closing sector of a forcing ring by a square and a tipped fan. Start with three sectors, then four and five, using either logged forcing sector in either orientation. On the exposed paths h-m-L and h-n-R add hL and hR. Fill h,L,w,R with a center, tip its four triangles, and add the tipped fan from w along the first sector's rim path.",
    "why": "The square gives an exhaustive split: its corners form a proper cycle avoiding the center color, so h=w or L=R. This is a small search with a forced alternative; it does not assume the closed ring's forcing survives opening.",
    "compute": "There are at most 1,344 oriented words before symmetry reduction. Test h=w and then h≠w with L=R on each assembled disk. For this and every search below, certify a hit with reconstructible parameters, verified simple plane face walks with triangular bounded faces, and a checked refutation of the unrestricted CNF: exactly one color per vertex; for k=min(deg(v),3)>0 and each (k−1)-color set S, require some neighbor of v to have a color outside S. Add no proper-edge clauses.",
    "progress_signal": "Both branches must reject on the same word. One rejected branch is a reusable relation, not a counterexample. No unrestricted rejection is known; the logged evidence favors the conjecture on the tested families."
  },
  {
    "idea": "Make one degree-four vertex observe four fan omissions on a filled 3×3 square grid. Split nine consecutive boundary vertices into four overlapping two-edge paths. Give each path a tipped fan with apex w_i, join successive apices across their shared endpoint, and add y adjacent exactly to the four apices.",
    "why": "The grid tables are reusable, but the old census did not couple four omitted colors in one neighborhood. A matching test handles the new demand without enumerating apex and tip colorings.",
    "compute": "For one grid assignment at a time, check every vertex outside the nine-vertex path and require each two-edge path P_i to be proper. Set L_i to the palette minus the colors on P_i. The assignment extends exactly when the four lists have a matching of size at least three: use the matched colors at their apices, choose any allowed color at the remaining apices, and give each tip its triangle's missing color. Use tile rows that have not prematurely checked the path vertices.",
    "progress_signal": "A failed matching has a short diagnosis: either all four lists lie in one color pair, or at least three are the same singleton. A filling rejects only if no otherwise admissible grid assignment escapes those failures."
  },
  {
    "idea": "Search the paper's selectively marked punctures as one family. Start with G14 slit along x-v-y through a critical vertex and opposite rim neighbors. For B, start with B−ab and the new degree-three vertex adjacent to a,z1,b; then try single-edge punctures and tree cuts of two through seven faces leaving a simple outer polygon. Keep the designated critical vertices unmarked.",
    "why": "The slit is the cheaper first test. The guarded ab cut forces a≠b without restoring ab as a neighborhood witness. The paper's proper-coloring obstruction motivates these cuts but does not justify discarding any nonproper map.",
    "compute": "Use only eligible surviving original faces, avoiding both copies of a split critical vertex. For each cut, choose a still-uncovered mark mask M and solve it. A satisfying core map c covers exactly the masks M′ contained in its rainbow faces for which every vertex deficient on its actual core neighborhood is incident to M′. Block that entire collection and repeat. This tests all masks without enumerating 4^36 maps or assuming that adding marks is monotone.",
    "progress_signal": "One core witness can dispose of many masks. Exhaustion excludes the cut; a mask with no witness gives a specific cut and tip list for unrestricted certification."
  },
  {
    "idea": "Turn the all-equal three-sector disk into a four-port implication. Add the three endpoint chords cutting off the ears through the sector vertices 3, then slit m0-h-m1 to expose m0,hL,m1,hR. Use rotated copies as side squares between a six-rim wheel and an outer six-cycle.",
    "why": "The nine degree-three guards keep their neighborhoods. Thus hL=hR implies m0=m1 even after attachment. The wheel center z receives no new neighbors, so it tests whether several such implications can prevent a third rim color.",
    "compute": "Leave three consecutive side squares as unmarked single diagonals. Fill the other three with slit patches or marked diagonal-path tiles of length one or two, using at least one slit patch. Tabulate joint boundary colors and neighbor masks per patch, join them, and enforce every demand except z's. Record the attainable color sets on the six rim vertices.",
    "progress_signal": "A fixed filling rejects exactly when no attainable rim set has size at least three. Keep unequal split-hub rows: the implication gives no license to discard them."
  },
  {
    "idea": "Couple compound pole strips on a triangle of different pole pairs before trying the cube or pentagonal-wheel versions. Use outer hexagon p0,r0,p1,r1,p2,r2 and join h to all three p's. In each quadrangle p_i,h,p_(i+1),r_i, place two or three sectors in series with poles p_i,p_(i+1).",
    "why": "This is the smallest proposed skeleton on which two equalities and an inequality could conflict. It differs from both a closed strip with one pole pair and the logged cube filled with single tiles.",
    "compute": "Use either diagonal, path length one or two, arbitrary triangle marks, and at most one direct pole edge per block. Check r_i and private vertices locally. Retain the named colors and correlated masks at h and both poles; union masks before testing assembled degrees. Start with repeated blocks and then mixed triples. The same four-corner tables serve the radial K4 and pentagonal-wheel alternatives when all four corners are shared.",
    "progress_signal": "Look for a pole relation that survives added neighbors. Only an empty join over all pole patterns is a rejection; composing equal-only and unequal-only labels taken from isolated closed strips is not exact."
  },
  {
    "idea": "Separate forced inequality from adjacency in B−a. Tip selected bounded faces avoiding v3 in copy 1, v9 in copy 2, and v3 in copy 3. Delete a nonempty set of outer edges, each from a different tipped triangle; start with one edge, then consecutive edges.",
    "why": "After deletion of a tipped base edge uv, the tip still forces u≠v, but neither endpoint sees the other. This boundary operation is genuinely different from cutting first and marking intact triangles afterward.",
    "compute": "Fix the deletions and insert their mandatory tips first. Keep each broken triangle's tip as an ordinary four-valued vertex in the core solver: its color must be shared across all three corner demands. Apply the rainbow-face/deficient-vertex mask search only to the remaining intact triangles. Verify the outer walk after consecutive deletions.",
    "progress_signal": "A rejection must survive all four choices at every broken tip. Failure only when those tips are assigned their triangles' missing colors is not evidence against the conjecture."
  },
  {
    "idea": "Give two bare degree-four fan apices a shared potential witness. Use concentric seven-cycles with matching rungs and cone the inner cycle. Label the outer rim x,a0,a1,a2,b2,b1,b0; attach u to x and the a-triple, and v to x and the b-triple.",
    "why": "Neither target can acquire a witness from an interior tile. For example, triples 010 and 232 require x to be in disjoint color pairs. This is a realizable test condition to search for, not a reason to prescribe either trace.",
    "compute": "Fill annular squares with either diagonal-path orientation at length one or two and vary the triangle marks before adding the bare fans. For each joint assignment retain the two triple-color sets A,B and the actual color of x. Require both |A∪{φ(x)}|≥3 and |B∪{φ(x)}|≥3, including the colors of u and v when checking their neighbors.",
    "progress_signal": "Prioritize a filling that passes either apex demand separately but not both together. The decisive test is emptiness over all joint traces, including traces where a triple already has three colors."
  },
  {
    "idea": "Close three long seams cyclically, with two consecutive unmarked targets on each. Use spokes h-x_i-y_i-z_i-b_i and outer arcs b_i-d_i-b_(i+1). In each intervening decagon first require z_(i+1) adjacent to both x_i and y_i, or reflect that requirement. A second family uses a cross-chord between the two target pairs.",
    "why": "The shared helper is a variable on the next seam, not a private color choice. This couples three adjacent-target tests without trying to prescribe the already-excluded trace 01023.",
    "compute": "Start with polygonal decagons and repeated sectors, then mixed orientations; allow one interior vertex in the cross-chord family. Mark only faces avoiding all targets. Keep both spoke traces and all spoke neighbor masks from one sector assignment. Join cyclically, disallow duplicate nonseam edges, and check final thresholds including the union of all three masks at h.",
    "progress_signal": "A useful intermediate result is a sector triple whose pairwise joins succeed but whose cyclic join is empty. Check that emptiness with h fixed only by global color symmetry, not by fixing any spoke trace."
  },
  {
    "idea": "Put skipping fans on opposite long sides of a filled 3×6 grid. On each side numbered 0 through 6 add chords 02,24,46, then give the path 0,2,4,6 a fully tipped fan with its own apex. Leave the skipped ears unmarked.",
    "why": "Each fan restricts the colors of the two boundary neighbors of a skipped vertex without adding a neighbor to that vertex. Unlike the four-omission test, the critical demands here remain on the grid itself.",
    "compute": "Use length-one and length-two marked diagonal-path tiles. Require all grid vertices except the eight retained vertices to meet their original demands. Each retained subsequence must be proper and use at most three colors. This is exact: choose an absent color independently for each apex, then assign missing-color tips. Start with repeated tile columns before mixed width-three transfers.",
    "progress_signal": "A tile array admitting either side restriction alone but neither simultaneously is a candidate only if the two-sided test is empty with independent apex colors."
  },
  {
    "idea": "Join two partially marked disks on two disjoint seams and put a bare target in the resulting hole. Give each disk boundary order p0,…,p4,a,q4,…,q0,b,c and one interior vertex. Match both labeled paths and cone the hole p4,a_A,q4,a_B to a new degree-four vertex.",
    "why": "The same color alignment must work on both seams, and the hole center imposes a third joint condition. This is outside the single-seam census, but its larger interface makes it a later search.",
    "compute": "Start with halves whose interior vertex neighbors a target on each seam. Avoid marks at p1,p2,q1,q2 and at b_A,c_A on side A. Retain one row containing colors and masks on both paths and the private a; check other vertices locally. Match both paths in the same color names, try all four center colors, and test the deferred vertices on the assembled graph.",
    "progress_signal": "Distinguish failure to align the two seams from failure at the hole center by deferring its demand last. Either gives a candidate only if the unrestricted join is empty and the gluing leaves a simple near-triangulation."
  }
]
